:- encoding(utf8).
% LZ-String compressToEncodedURIComponent (pieroxy/lz-string 1.5.0),
% ported to Prolog: the format read by g4mic-share.js in SWI-Tinker.
% Strings are taken as sequences of UTF-16 code units, as in JavaScript.

:- module(lzstring, [lz_compress_uri/2]).
:- op(700, xfx, =).
:- use_module(library(assoc)).
:- use_module(library(lists)).

lz_compress_uri(Text, Out) :-
    atom_codes(Text, Cs0),
    utf16_units(Cs0, Cs),
    empty_assoc(D0), empty_assoc(T0),
    lz_loop(Cs, lz(D0, T0, [], 2, 3, 2, []), St),
    St = lz(_, _, W, _, _, NB, Bits0),
    (   W == []
    ->  Bits1 = Bits0, NB1 = NB
    ;   lz_emit(W, St, lz(_, _, _, E1, _, NB0, Bits1)),
        dec_enlarge(E1, NB0, _, NB1)
    ),
    put_bits(2, NB1, Bits1, Bits2),
    reverse(Bits2, Bits),
    length(Bits, L), Pad is 6 - (L mod 6),
    length(Zs, Pad), maplist(=(0), Zs),
    append(Bits, Zs, All),
    chunks6(All, Vals),
    Key = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+-$",
    string_codes(Key, KC),
    maplist([V, C]>>nth0(V, KC, C), Vals, OutC),
    atom_codes(Out, OutC).

utf16_units([], []).
utf16_units([C|Cs], Us) :-
    (   C > 0xFFFF
    ->  C1 is C - 0x10000, H is 0xD800 + (C1 >> 10), L is 0xDC00 + (C1 /\ 0x3FF),
        Us = [H, L|Us1]
    ;   Us = [C|Us1]
    ),
    utf16_units(Cs, Us1).

% state lz(Dict, ToCreate, W, EnlargeIn, DictSize, NumBits, RevBits)
lz_loop([], S, S).
lz_loop([C|Cs], lz(D0, T0, W, E, DS, NB, B), S) :-
    (   get_assoc([C], D0, _)
    ->  D1 = D0, T1 = T0, DS1 = DS
    ;   put_assoc([C], D0, DS, D1), put_assoc([C], T0, true, T1), DS1 is DS + 1
    ),
    append(W, [C], WC),
    (   get_assoc(WC, D1, _)
    ->  lz_loop(Cs, lz(D1, T1, WC, E, DS1, NB, B), S)
    ;   lz_emit(W, lz(D1, T1, W, E, DS1, NB, B), lz(D2, T2, _, E2, DS2, NB2, B2)),
        dec_enlarge(E2, NB2, E3, NB3),
        put_assoc(WC, D2, DS2, D3), DS3 is DS2 + 1,
        lz_loop(Cs, lz(D3, T2, [C], E3, DS3, NB3, B2), S)
    ).

% output the code for W (state threaded)
lz_emit(W, lz(D, T, W0, E, DS, NB, B), lz(D, T1, W0, E1, DS, NB1, B1)) :-
    (   get_assoc(W, T, _)
    ->  W = [C0|_],
        (   C0 < 256
        ->  put_bits(0, NB, B, Ba), put_bits(C0, 8, Ba, B1)
        ;   put_bits(1, NB, B, Ba), put_bits(C0, 16, Ba, B1)
        ),
        dec_enlarge(E, NB, E1, NB1),
        del_assoc(W, T, _, T1)
    ;   get_assoc(W, D, V),
        put_bits(V, NB, B, B1), E1 = E, NB1 = NB, T1 = T
    ).

dec_enlarge(E, NB, E1, NB1) :-
    E0 is E - 1,
    (   E0 =:= 0 -> E1 is 2 ** NB, NB1 is NB + 1 ; E1 = E0, NB1 = NB ).

% append N bits of V, least significant first, to the reversed bit list
put_bits(_, 0, B, B) :- !.
put_bits(V, N, B, B1) :-
    Bit is V /\ 1, V1 is V >> 1, N1 is N - 1,
    put_bits(V1, N1, [Bit|B], B1).

chunks6([], []).
chunks6([A,B,C,D,E,F|R], [V|Vs]) :-
    V is A*32 + B*16 + C*8 + D*4 + E*2 + F,
    chunks6(R, Vs).
