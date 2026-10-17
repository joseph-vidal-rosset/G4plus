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
   composer/g4.js composer/g4.html composer/modal.html "$T/composer/"
cp nkt/web/composer.html "$T/nkt/composer.html"
NEW='<div>Query builders: <a href="composer/g4.html" target="_blank">propositional and first-order logic (G4+)</a> · <a href="nkt/composer.html" target="_blank">temporal logic (Volpe)</a> · <a href="composer/modal.html" target="_blank">modal logic</a></div>'
OLD1='<div>Temporal logic (Volpe): <a href="nkt/composer.html" target="_blank">nkt query builder</a></div>'
OLD2='<div>Query builders: <a href="composer/g4.html" target="_blank">propositional and first-order logic (G4+)</a> · <a href="nkt/composer.html" target="_blank">temporal logic (Volpe)</a></div>'
if grep -qF 'composer/modal.html' "$T/tinker.html"; then
    echo "banner already up to date"
else
    done=no
    for OLD in "$OLD1" "$OLD2"; do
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
echo "query builders installed in $T"
