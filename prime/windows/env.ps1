# Dot-source from the windows directory for this PowerShell process only.
$leanBase = $PSScriptRoot
$leanSys = Join-Path $leanBase 'lean-4.35.0-windows'
$mlBase = Join-Path $leanBase 'ml'
$libPathList = @($mlBase) + @(Get-ChildItem -LiteralPath (Join-Path $mlBase '.lake/packages') -Directory | ForEach-Object { $_.FullName })
$leanBin = Join-Path $leanSys 'bin'
$env:PATH = (@($leanBin) + @($env:PATH -split ';' | Where-Object { $_ -ne $leanBin })) -join ';'
$env:LEAN_PATH = (@($libPathList | ForEach-Object { Join-Path $_ '.lake/build/lib/lean' }) + @($leanBase,$mlBase)) -join ';'
$env:LEAN_SRC_PATH = ($libPathList + @($leanBase)) -join ';'
$env:MATHLIB_CACHE_DIR = Join-Path $leanBase 'cache'
$env:TMP = Join-Path $leanBase 'temp'
$env:TEMP = $env:TMP
$env:PYTHONUTF8 = '1'
$env:PYTHONDONTWRITEBYTECODE = '1'
[Console]::OutputEncoding = [System.Text.UTF8Encoding]::new($false)

