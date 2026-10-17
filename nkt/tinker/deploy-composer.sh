#!/bin/sh
# Install the query builders in a SWI-Tinker directory.
# Usage, from the root of the G4plus repository (or of an unpacked copy):
#   sudo sh nkt/tinker/deploy-composer.sh /usr/local/wasm/swipl-10.0.1/src/wasm/demos/tinker
# Copies composer/ (shared style and script, G4+ builder) and the nkt
# builder, and replaces the old banner line of tinker.html by the line
# that links both builders. Run it again after any change: it is idempotent.
set -e
T=${1:?usage: deploy-composer.sh TINKER_DIR}
[ -f "$T/tinker.html" ] || { echo "no tinker.html in $T"; exit 1; }
mkdir -p "$T/composer" "$T/nkt"
cp composer/composer.css composer/composer.js composer/lz-string.min.js \
   composer/g4.js composer/g4.html "$T/composer/"
cp nkt/web/composer.html "$T/nkt/composer.html"
OLD='<div>Temporal logic (Volpe): <a href="nkt/composer.html" target="_blank">nkt query builder</a></div>'
NEW='<div>Query builders: <a href="composer/g4.html" target="_blank">propositional and first-order logic (G4+)</a> · <a href="nkt/composer.html" target="_blank">temporal logic (Volpe)</a></div>'
if grep -qF "$OLD" "$T/tinker.html"; then
    cp "$T/tinker.html" "$T/tinker.html.bak-composer"
    sed -i "s#$OLD#$NEW#" "$T/tinker.html"
    echo "banner updated (backup: tinker.html.bak-composer)"
elif grep -qF 'composer/g4.html' "$T/tinker.html"; then
    echo "banner already up to date"
else
    echo "banner line not found: tinker.html left unchanged"
fi
echo "query builders installed in $T"
