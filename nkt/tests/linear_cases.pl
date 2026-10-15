:- encoding(utf8).
% Instances of schemas characteristic of linear time (Kl), each valid in
% Kl and not in transitive frames, or needing conn< for its proof:
% connectedness in F and P, FP and PF, Lemmon's axioms for G and H,
% PA → H(PA ∨ A ∨ FA), sequents with relational premisses, and the case
% where a witness coincides with the current point (eq_point).
c(between,[rel(s,x),rel(x,t),lf(s,at('Q')),lf(t,at('R'))],lf(x,and(p(at('Q')),f(at('R'))))).
c(between,[rel(s,x),rel(x,t),lf(s,at('R')),lf(t,at('R'))],lf(x,and(p(at('R')),f(at('R'))))).
c(between,[rel(s,x),rel(x,t),lf(s,at('R')),lf(t,and(at('S'),at('S')))],lf(x,and(p(at('R')),f(and(at('S'),at('S')))))).
c(between,[rel(s,x),rel(x,t),lf(s,p(at('S'))),lf(t,at('Q'))],lf(x,and(p(p(at('S'))),f(at('Q'))))).
c(dense_free,[rel(s,x),rel(t,x),lf(s,h(at('Q'))),lf(t,h(at('Q'))),lf(s,at('Q')),lf(t,at('Q'))],lf(x,imp(h(imp(at('Q'),bot)),bot))).
c(dense_free,[rel(s,x),rel(t,x),lf(s,h(at('S'))),lf(t,h(at('S'))),lf(s,at('S')),lf(t,at('S'))],lf(x,imp(h(imp(at('S'),bot)),bot))).
c(dense_free,[rel(s,x),rel(t,x),lf(s,h(h(at('R')))),lf(t,h(h(at('R')))),lf(s,h(at('R'))),lf(t,h(at('R')))],lf(x,imp(h(imp(h(at('R')),bot)),bot))).
c(dense_free,[rel(s,x),rel(t,x),lf(s,h(imp(at('S'),bot))),lf(t,h(imp(at('S'),bot))),lf(s,imp(at('S'),bot)),lf(t,imp(at('S'),bot))],lf(x,imp(h(imp(imp(at('S'),bot),bot)),bot))).
c(eq_point,[lf(x,f(p(at('Q')))),lf(x,imp(p(at('Q')),bot)),lf(x,imp(f(at('Q')),bot))],lf(x,at('Q'))).
c(eq_point,[lf(x,f(p(p(at('R'))))),lf(x,imp(p(p(at('R'))),bot)),lf(x,imp(f(p(at('R'))),bot))],lf(x,p(at('R')))).
c(eq_point_p,[lf(x,p(f(at('Q')))),lf(x,imp(p(at('Q')),bot)),lf(x,imp(f(at('Q')),bot))],lf(x,at('Q'))).
c(eq_point_p,[lf(x,p(f(at('R')))),lf(x,imp(p(at('R')),bot)),lf(x,imp(f(at('R')),bot))],lf(x,at('R'))).
c(eq_point_p,[lf(x,p(f(at('S')))),lf(x,imp(p(at('S')),bot)),lf(x,imp(f(at('S')),bot))],lf(x,at('S'))).
c(f_fut,[],lf(x,imp(f(at('Q')),g(imp(imp(p(at('Q')),bot),imp(imp(at('Q'),bot),f(at('Q')))))))).
c(f_fut,[],lf(x,imp(f(at('S')),g(imp(imp(p(at('S')),bot),imp(imp(at('S'),bot),f(at('S')))))))).
c(f_fut,[],lf(x,imp(f(imp(at('R'),bot)),g(imp(imp(p(imp(at('R'),bot)),bot),imp(imp(imp(at('R'),bot),bot),f(imp(at('R'),bot)))))))).
c(fp,[],lf(x,imp(f(p(at('Q'))),imp(imp(p(at('Q')),bot),imp(imp(at('Q'),bot),f(at('Q'))))))).
c(fp,[],lf(x,imp(f(p(at('S'))),imp(imp(p(at('S')),bot),imp(imp(at('S'),bot),f(at('S'))))))).
c(fp,[],lf(x,imp(f(p(p(at('R')))),imp(imp(p(p(at('R'))),bot),imp(imp(p(at('R')),bot),f(p(at('R')))))))).
c(fp,[],lf(x,imp(f(p(imp(at('S'),bot))),imp(imp(p(imp(at('S'),bot)),bot),imp(imp(imp(at('S'),bot),bot),f(imp(at('S'),bot))))))).
c(lemmon_g,[],lf(x,imp(imp(g(imp(and(at('Q'),g(at('Q'))),at('R'))),bot),g(imp(and(at('R'),g(at('R'))),at('Q')))))).
c(lemmon_g,[],lf(x,imp(imp(g(imp(and(at('Q'),g(at('Q'))),imp(at('S'),bot))),bot),g(imp(and(imp(at('S'),bot),g(imp(at('S'),bot))),at('Q')))))).
c(lemmon_g,[],lf(x,imp(imp(g(imp(and(at('R'),g(at('R'))),imp(at('S'),bot))),bot),g(imp(and(imp(at('S'),bot),g(imp(at('S'),bot))),at('R')))))).
c(lemmon_g,[],lf(x,imp(imp(g(imp(and(imp(at('R'),bot),g(imp(at('R'),bot))),at('S'))),bot),g(imp(and(at('S'),g(at('S'))),imp(at('R'),bot)))))).
c(lemmon_h,[],lf(x,imp(imp(h(imp(and(at('Q'),h(at('Q'))),at('Q'))),bot),h(imp(and(at('Q'),h(at('Q'))),at('Q')))))).
c(lemmon_h,[],lf(x,imp(imp(h(imp(and(at('Q'),h(at('Q'))),at('R'))),bot),h(imp(and(at('R'),h(at('R'))),at('Q')))))).
c(lemmon_h,[],lf(x,imp(imp(h(imp(and(imp(at('R'),bot),h(imp(at('R'),bot))),imp(at('S'),bot))),bot),h(imp(and(imp(at('S'),bot),h(imp(at('S'),bot))),imp(at('R'),bot)))))).
c(lin_f,[],lf(x,imp(and(f(at('Q')),f(at('R'))),imp(imp(f(and(at('Q'),at('R'))),bot),imp(imp(f(and(at('Q'),f(at('R')))),bot),f(and(f(at('Q')),at('R')))))))).
c(lin_f,[],lf(x,imp(and(f(at('Q')),f(imp(at('R'),bot))),imp(imp(f(and(at('Q'),imp(at('R'),bot))),bot),imp(imp(f(and(at('Q'),f(imp(at('R'),bot)))),bot),f(and(f(at('Q')),imp(at('R'),bot)))))))).
c(lin_f,[],lf(x,imp(and(f(f(at('Q'))),f(imp(at('R'),bot))),imp(imp(f(and(f(at('Q')),imp(at('R'),bot))),bot),imp(imp(f(and(f(at('Q')),f(imp(at('R'),bot)))),bot),f(and(f(f(at('Q'))),imp(at('R'),bot)))))))).
c(lin_f,[],lf(x,imp(and(f(f(at('S'))),f(at('Q'))),imp(imp(f(and(f(at('S')),at('Q'))),bot),imp(imp(f(and(f(at('S')),f(at('Q')))),bot),f(and(f(f(at('S'))),at('Q')))))))).
c(lin_g,[],lf(x,imp(and(g(imp(at('Q'),at('R'))),f(at('Q'))),f(at('R'))))).
c(lin_g,[],lf(x,imp(and(g(imp(at('R'),at('Q'))),f(at('R'))),f(at('Q'))))).
c(lin_g,[],lf(x,imp(and(g(imp(h(at('S')),at('R'))),f(h(at('S')))),f(at('R'))))).
c(lin_g,[],lf(x,imp(and(g(imp(imp(at('R'),at('R')),imp(at('S'),bot))),f(imp(at('R'),at('R')))),f(imp(at('S'),bot))))).
c(lin_p,[],lf(x,imp(and(p(at('Q')),p(at('R'))),imp(imp(p(and(at('Q'),at('R'))),bot),imp(imp(p(and(at('Q'),p(at('R')))),bot),p(and(p(at('Q')),at('R')))))))).
c(lin_p,[],lf(x,imp(and(p(at('S')),p(at('S'))),imp(imp(p(and(at('S'),at('S'))),bot),imp(imp(p(and(at('S'),p(at('S')))),bot),p(and(p(at('S')),at('S')))))))).
c(lin_p,[],lf(x,imp(and(p(at('S')),p(p(at('S')))),imp(imp(p(and(at('S'),p(at('S')))),bot),imp(imp(p(and(at('S'),p(p(at('S'))))),bot),p(and(p(at('S')),p(at('S'))))))))).
c(lin_p,[],lf(x,imp(and(p(imp(at('R'),bot)),p(f(at('R')))),imp(imp(p(and(imp(at('R'),bot),f(at('R')))),bot),imp(imp(p(and(imp(at('R'),bot),p(f(at('R'))))),bot),p(and(p(imp(at('R'),bot)),f(at('R'))))))))).
c(p_hist,[],lf(x,imp(p(at('Q')),h(imp(imp(p(at('Q')),bot),imp(imp(at('Q'),bot),f(at('Q')))))))).
c(p_hist,[],lf(x,imp(p(imp(at('R'),bot)),h(imp(imp(p(imp(at('R'),bot)),bot),imp(imp(imp(at('R'),bot),bot),f(imp(at('R'),bot)))))))).
c(p_hist,[],lf(x,imp(p(imp(at('S'),at('Q'))),h(imp(imp(p(imp(at('S'),at('Q'))),bot),imp(imp(imp(at('S'),at('Q')),bot),f(imp(at('S'),at('Q'))))))))).
c(pf,[],lf(x,imp(p(f(at('Q'))),imp(imp(p(at('Q')),bot),imp(imp(at('Q'),bot),f(at('Q'))))))).
c(pf,[],lf(x,imp(p(f(at('S'))),imp(imp(p(at('S')),bot),imp(imp(at('S'),bot),f(at('S'))))))).
c(pf,[],lf(x,imp(p(f(g(at('R')))),imp(imp(p(g(at('R'))),bot),imp(imp(g(at('R')),bot),f(g(at('R')))))))).
c(pf,[],lf(x,imp(p(f(imp(at('S'),at('S')))),imp(imp(p(imp(at('S'),at('S'))),bot),imp(imp(imp(at('S'),at('S')),bot),f(imp(at('S'),at('S')))))))).
c(three,[rel(x,s),rel(x,t),rel(x,u),lf(s,at('Q')),lf(t,at('R')),lf(u,imp(at('Q'),bot))],lf(x,imp(imp(f(and(at('Q'),f(at('R')))),bot),imp(imp(f(and(at('R'),f(at('Q')))),bot),f(and(at('Q'),at('R'))))))).
c(three,[rel(x,s),rel(x,t),rel(x,u),lf(s,imp(at('R'),bot)),lf(t,imp(at('R'),bot)),lf(u,imp(imp(at('R'),bot),bot))],lf(x,imp(imp(f(and(imp(at('R'),bot),f(imp(at('R'),bot)))),bot),imp(imp(f(and(imp(at('R'),bot),f(imp(at('R'),bot)))),bot),f(and(imp(at('R'),bot),imp(at('R'),bot))))))).
c(three,[rel(x,s),rel(x,t),rel(x,u),lf(s,imp(at('S'),at('S'))),lf(t,at('R')),lf(u,imp(imp(at('S'),at('S')),bot))],lf(x,imp(imp(f(and(imp(at('S'),at('S')),f(at('R')))),bot),imp(imp(f(and(at('R'),f(imp(at('S'),at('S'))))),bot),f(and(imp(at('S'),at('S')),at('R'))))))).
c(two_fut,[rel(x,s),rel(x,t),lf(s,at('Q'))],lf(t,imp(imp(p(at('Q')),bot),imp(imp(at('Q'),bot),f(at('Q')))))).
c(two_fut,[rel(x,s),rel(x,t),lf(s,at('S'))],lf(t,imp(imp(p(at('S')),bot),imp(imp(at('S'),bot),f(at('S')))))).
c(two_fut,[rel(x,s),rel(x,t),lf(s,h(at('R')))],lf(t,imp(imp(p(h(at('R'))),bot),imp(imp(h(at('R')),bot),f(h(at('R'))))))).
c(two_fut,[rel(x,s),rel(x,t),lf(s,imp(at('R'),bot))],lf(t,imp(imp(p(imp(at('R'),bot)),bot),imp(imp(imp(at('R'),bot),bot),f(imp(at('R'),bot)))))).
c(two_past,[rel(s,x),rel(t,x),lf(s,at('Q'))],lf(t,imp(imp(p(at('Q')),bot),imp(imp(at('Q'),bot),f(at('Q')))))).
c(two_past,[rel(s,x),rel(t,x),lf(s,at('R'))],lf(t,imp(imp(p(at('R')),bot),imp(imp(at('R'),bot),f(at('R')))))).
c(two_past,[rel(s,x),rel(t,x),lf(s,and(at('Q'),at('Q')))],lf(t,imp(imp(p(and(at('Q'),at('Q'))),bot),imp(imp(and(at('Q'),at('Q')),bot),f(and(at('Q'),at('Q'))))))).
c(two_past,[rel(s,x),rel(t,x),lf(s,imp(at('S'),bot))],lf(t,imp(imp(p(imp(at('S'),bot)),bot),imp(imp(imp(at('S'),bot),bot),f(imp(at('S'),bot)))))).
