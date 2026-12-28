import Cache.Hashing

open Cache IO Hashing System in
def main (args : List String) : IO Unit := do
  CacheM.run do
    let roots ← parseArgs ("get" :: args)
    let memo ← getHashMemo roots
    let map ← memo.filterByRootModules roots.keys
    for (mod, key) in map.toArray do
      IO.println s!"{key.asLTar} {mod}"

