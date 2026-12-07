$ErrorActionPreference = 'Stop'

$Repo = 'Boughzala-ayoub/errata'
$Tool = 'errata'
$Url = "https://raw.githubusercontent.com/$Repo/main/$Tool.py"
$InstallDir = if ($env:INSTALL_DIR) { $env:INSTALL_DIR } else { Join-Path $env:LOCALAPPDATA "Programs\$Tool" }

$PyCmd = $null
foreach ($candidate in @(@('python'), @('py', '-3'))) {
    try {
        $exe = $candidate[0]
        $prefix = if ($candidate.Length -gt 1) { $candidate[1..($candidate.Length - 1)] } else { @() }
        & $exe @prefix -c "import sys; sys.exit(0 if sys.version_info >= (3, 11) else 1)" 2>$null
        if ($LASTEXITCODE -eq 0) {
            $PyCmd = ($candidate -join ' ')
            break
        }
    } catch {}
}

if (-not $PyCmd) {
    throw "Python 3.11 or newer is required on PATH."
}

New-Item -ItemType Directory -Force -Path $InstallDir | Out-Null
$ScriptPath = Join-Path $InstallDir "$Tool.py"
$ShimPath = Join-Path $InstallDir "$Tool.cmd"

Invoke-WebRequest -UseBasicParsing -Uri $Url -OutFile $ScriptPath
Set-Content -Path $ShimPath -Encoding ASCII -Value "@echo off`r`n$PyCmd `"%~dp0$Tool.py`" %*`r`n"

$UserPath = [Environment]::GetEnvironmentVariable('Path', 'User')
$Entries = @()
if ($UserPath) { $Entries = $UserPath -split ';' | Where-Object { $_ } }
if ($Entries -notcontains $InstallDir) {
    $NewPath = ($Entries + $InstallDir) -join ';'
    [Environment]::SetEnvironmentVariable('Path', $NewPath, 'User')
    $env:Path = "$InstallDir;$env:Path"
    Write-Host "Added $InstallDir to your User PATH."
}

Write-Host "Installed $Tool -> $ScriptPath"
Write-Host ""
Write-Host "Try it now (open a new terminal if needed):"
Write-Host "  $Tool deps"
Write-Host "  $Tool known <package>"
Write-Host ""
Write-Host "Register as an MCP server:"
Write-Host "  claude mcp add $Tool --scope user -- $PyCmd `"$ScriptPath`" --mcp"
Write-Host "  codex mcp add $Tool -- $PyCmd `"$ScriptPath`" --mcp"
