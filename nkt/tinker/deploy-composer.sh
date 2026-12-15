#!/bin/sh
# Install the query builders in a SWI-Tinker directory.
# Usage, from the root of the G4plus repository (or of an unpacked copy):
#   sudo sh nkt/tinker/deploy-composer.sh /usr/local/wasm/swipl-10.0.1/src/wasm/demos/tinker
# Copies composer/ (shared style and script, G4+ builder) and the nkt
# builder, and replaces the old banner line of tinker.html by the line
# that links both builders, and teaches the Fitch renderer of tinker.html
# Klüwer's \fitchmodalh (fitch-modal-patch.py). Run it again after any
# change: it is idempotent.
set -e
T=${1:?usage: deploy-composer.sh TINKER_DIR}
[ -f "$T/tinker.html" ] || { echo "no tinker.html in $T"; exit 1; }
mkdir -p "$T/composer" "$T/nkt"
cp composer/composer.css composer/composer.js composer/lz-string.min.js \
   composer/g4.js composer/g4.html composer/modal.html \
   composer/b2b.html composer/b2b-tree.js composer/b2b.css "$T/composer/"
cp nkt/web/composer.html "$T/nkt/composer.html"
NEW='<div>Query builders: <a href="composer/g4.html" target="_blank">propositional and first-order logic (G4+)</a> · <a href="composer/modal.html" target="_blank">modal logic (G4m, nkm)</a> · <a href="nkt/composer.html" target="_blank">temporal logic (Volpe)</a> · <a href="composer/b2b.html" target="_blank">refutation trees (BethToBell)</a></div>'
OLD4='<div>Query builders: <a href="composer/g4.html" target="_blank">propositional and first-order logic (G4+)</a> · <a href="composer/modal.html" target="_blank">modal logic (G4m, nkm)</a> · <a href="nkt/composer.html" target="_blank">temporal logic (Volpe)</a></div>'
OLD3='<div>Query builders: <a href="composer/g4.html" target="_blank">propositional and first-order logic (G4+)</a> · <a href="nkt/composer.html" target="_blank">temporal logic (Volpe)</a> · <a href="composer/modal.html" target="_blank">modal logic</a></div>'
OLD1='<div>Temporal logic (Volpe): <a href="nkt/composer.html" target="_blank">nkt query builder</a></div>'
OLD2='<div>Query builders: <a href="composer/g4.html" target="_blank">propositional and first-order logic (G4+)</a> · <a href="nkt/composer.html" target="_blank">temporal logic (Volpe)</a></div>'
if grep -qF 'refutation trees (BethToBell)' "$T/tinker.html"; then
    echo "banner already up to date"
else
    done=no
    for OLD in "$OLD1" "$OLD2" "$OLD3" "$OLD4"; do
        if [ $done = no ] && grep -qF "$OLD" "$T/tinker.html"; then
            cp "$T/tinker.html" "$T/tinker.html.bak-composer"
            sed -i "s#$OLD#$NEW#" "$T/tinker.html"
            echo "banner updated (backup: tinker.html.bak-composer)"
            done=yes
        fi
    done
    [ $done = yes ] || echo "banner line not found: tinker.html left unchanged"
fi
# the Fitch renderer: \fitchmodalh (□ in the margin of strict subproofs)
python3 "$(dirname "$0")/fitch-modal-patch.py" "$T/tinker.html"
# G4m (g4m/g4m.pl), loaded by prover_loader.pl beside nkt
if [ -f g4m/g4m.pl ]; then
    mkdir -p "$T/g4m" && cp g4m/g4m.pl "$T/g4m/g4m.pl"
    if ! grep -qF "g4m/g4m.pl" "$T/prover_loader.pl"; then
        cp "$T/prover_loader.pl" "$T/prover_loader.pl.bak-g4m"
        if grep -qF ":- ['nkt/nkt.pl']." "$T/prover_loader.pl"; then
            sed -i "/^:- \\['nkt\\/nkt.pl'\\]\\./a % Load G4m, G4+ for modal logic (module g4m), used by nkm\\n:- ['g4m/g4m.pl']." "$T/prover_loader.pl"
        else
            printf "\n:- ['g4m/g4m.pl'].\n" >> "$T/prover_loader.pl"
        fi
        echo "prover_loader.pl: G4m added (backup: prover_loader.pl.bak-g4m)"
    fi
fi
# BethToBell (b2b/bethtobell.pl): its page loads it by itself, and
# prover_loader.pl loads it too, for b2b/1 in SWI-Tinker
if [ -f b2b/bethtobell.pl ]; then
    mkdir -p "$T/b2b" && cp b2b/bethtobell.pl "$T/b2b/bethtobell.pl"
    if ! grep -qF "b2b/bethtobell.pl" "$T/prover_loader.pl"; then
        cp "$T/prover_loader.pl" "$T/prover_loader.pl.bak-b2b"
        printf "\n:- ['b2b/bethtobell.pl'].\n" >> "$T/prover_loader.pl"
        echo "prover_loader.pl: BethToBell added (backup: prover_loader.pl.bak-b2b)"
    fi
fi
echo "query builders installed in $T"
