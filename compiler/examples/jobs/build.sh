#!/bin/sh
# Compile the model, then the command line and the page. From any folder.
set -e
here=$(cd "$(dirname "$0")" && pwd)
(cd "$here/../.." && cargo run --offline --quiet --bin compiler -- rust --program \
    --input add --input cancel --input finished --input tick --ask status --ask line \
    "$here/jobs.mcrl2" "$here/generated")
cd "$here/app"
cargo build --offline --quiet --release
cargo build --offline --quiet --release --lib --target wasm32-unknown-unknown
cp target/wasm32-unknown-unknown/release/jobs.wasm "$here/web/jobs.wasm"
