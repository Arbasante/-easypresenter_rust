; ============================================================
; Instalador de ReadyShow para Windows
; Inno Setup 6
; ============================================================

#define MyAppName "ReadyShow"
#define MyAppVersion "0.5.1"
#define MyAppPublisher "Arbasante"
#define MyAppExeName "ReadyShow.exe"

#define BuildDir "target\x86_64-pc-windows-msvc\release"


[Setup]
AppId={{B4B6A5B0-6E2F-4F2C-9A9D-123456789ABC}}
AppName={#MyAppName}
AppVersion={#MyAppVersion}
AppPublisher={#MyAppPublisher}
; Instalar para el usuario actual: no depende de permisos ni del perfil de otro administrador.
PrivilegesRequired=lowest
UsePreviousAppDir=no
DefaultDirName={localappdata}\Programs\{#MyAppName}
DefaultGroupName={#MyAppName}
DisableProgramGroupPage=yes
OutputDir=Output
OutputBaseFilename=ReadyShow-Setup-{#MyAppVersion}
Compression=lzma2
SolidCompression=yes
WizardStyle=modern
ArchitecturesAllowed=x64
ArchitecturesInstallIn64BitMode=x64
UninstallDisplayIcon={app}\{#MyAppExeName}
SetupIconFile=assets\icon.ico


[Languages]
Name: "spanish"; MessagesFile: "compiler:Languages\Spanish.isl"


[Tasks]
Name: "desktopicon"; Description: "Crear un acceso directo en el escritorio"


[InstallDelete]
; Hasta la 0.5.0 se instalaban unos 3 GB de librerías de desarrollo que no se usan.
Type: files; Name: "{app}\lib\gstreamer-1.0\*.lib"
Type: files; Name: "{app}\lib\gstreamer-1.0\*.a"


[Files]

; ============================================================
; EJECUTABLE
; ============================================================
Source: "{#BuildDir}\{#MyAppExeName}"; DestDir: "{app}"; Flags: ignoreversion

; ============================================================
; DLLs
;
; El workflow copia aquí:
; - pdfium.dll
; - DLLs de GStreamer
; - DLLs de GLib
; - DLLs de dependencias
; ============================================================
Source: "{#BuildDir}\*.dll"; DestDir: "{app}"; Flags: ignoreversion


; ============================================================
; GSTREAMER PLUGINS
;
; El workflow crea:
;
; release\
;   lib\
;     gstreamer-1.0\
;
; ============================================================
Source: "{#BuildDir}\lib\gstreamer-1.0\*.dll"; DestDir: "{app}\lib\gstreamer-1.0"; Flags: ignoreversion
Source: "{#BuildDir}\libexec\gstreamer-1.0\gst-plugin-scanner.exe"; DestDir: "{app}\libexec\gstreamer-1.0"; Flags: ignoreversion

; ============================================================
; DATOS
; ============================================================
Source: "data\biblias.db"; DestDir: "{app}\data"; Flags: ignoreversion
Source: "data\biblias.db.gz"; DestDir: "{app}\data"; Flags: ignoreversion
Source: "data\*"; DestDir: "{app}\data"; Excludes: "biblias.db,biblas.db,biblias.db.gz,*.db-wal,*.db-shm"; Flags: ignoreversion recursesubdirs createallsubdirs skipifsourcedoesntexist

; ============================================================
; ASSETS
; ============================================================
Source: "assets\*"; DestDir: "{app}\assets"; Flags: ignoreversion recursesubdirs createallsubdirs skipifsourcedoesntexist


[Icons]
Name: "{group}\{#MyAppName}"; Filename: "{app}\{#MyAppExeName}"; IconFilename: "{app}\assets\icon.ico"
Name: "{group}\Desinstalar {#MyAppName}"; Filename: "{uninstallexe}"
Name: "{autodesktop}\{#MyAppName}"; Filename: "{app}\{#MyAppExeName}"; IconFilename: "{app}\assets\icon.ico"; Tasks: desktopicon


[Run]
Filename: "{app}\{#MyAppExeName}"; Description: "Ejecutar {#MyAppName}"; Flags: nowait postinstall skipifsilent runasoriginaluser
