from pathlib import Path
import json
import shutil
import subprocess
import time

base = Path('/tmp/oec/pnp-54212-bound/setup')
packages = Path('/workspace/pequalnp-proofs/lean/.lake/packages')
stage = base / 'verifier-stage'
binary = base / 'lean-4.36.0-linux/bin/leantar'
package_names = {'Mathlib': 'mathlib', 'Batteries': 'batteries', 'Aesop': 'aesop',
                 'Qq': 'Qq', 'ProofWidgets': 'proofwidgets', 'Plausible': 'plausible',
                 'ImportGraph': 'importGraph', 'LeanSearchClient': 'LeanSearchClient',
                 'Cli': 'Cli', 'Archive': 'mathlib', 'Counterexamples': 'mathlib'}
runtime_suffixes = ('.olean', '.olean.server', '.olean.private', '.ir', '.ir.sig')
manifest_path = base / 'verifier-runtime-install.jsonl'
started = time.monotonic()
done = 0
new_bytes = 0
with manifest_path.open('a') as manifest, (base / 'verifier-unpack.stdout').open('ab') as out, (base / 'verifier-unpack.stderr').open('ab') as err:
    for archive in sorted((base / 'mathlib-cache').glob('*.ltar')):
        if shutil.disk_usage(base).free < 96 * 1024 * 1024:
            print('STOP_LOW_DISK', done, shutil.disk_usage(base).free, flush=True)
            break
        if stage.exists():
            shutil.rmtree(stage)
        stage.mkdir()
        result = subprocess.run([str(binary), '-x', '-C', str(stage), str(archive)], stdout=out, stderr=err)
        if result.returncode:
            raise RuntimeError('leantar failed on ' + archive.name)
        files = [p for p in stage.rglob('*') if p.is_file()]
        oleans = [p for p in files if p.name.endswith('.olean')]
        if len(oleans) != 1:
            raise RuntimeError('unexpected module archive ' + archive.name)
        sample = oleans[0]
        parts = sample.relative_to(stage).parts
        lib_index = next(i for i in range(len(parts) - 1) if parts[i:i+2] == ('lib', 'lean'))
        module_parts = parts[lib_index + 2:]
        top = module_parts[0].split('.')[0]
        destination = packages / package_names[top] / '.lake/build/lib/lean'
        module_path = destination.joinpath(*module_parts)
        existing = module_path.exists()
        retained = []
        for p in files:
            if not p.name.endswith(runtime_suffixes):
                continue
            rel_parts = p.relative_to(stage).parts
            if rel_parts[lib_index:lib_index + 2] != ('lib', 'lean'):
                raise RuntimeError('unexpected runtime path ' + str(p))
            target = destination.joinpath(*rel_parts[lib_index + 2:])
            if target.exists():
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            size = p.stat().st_size
            p.replace(target)
            new_bytes += size
            retained.append({'path': str(target), 'bytes': size})
        manifest.write(json.dumps({'archive': archive.name, 'existing_module': existing, 'files': retained}) + '\n')
        manifest.flush()
        archive.unlink()
        shutil.rmtree(stage)
        done += 1
        if done % 250 == 0:
            print('PROGRESS', done, 'new_bytes', new_bytes, 'free', shutil.disk_usage(base).free, flush=True)
    else:
        print('COMPLETE', done, 'new_bytes', new_bytes, 'free', shutil.disk_usage(base).free, 'seconds', time.monotonic() - started, flush=True)
