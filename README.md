# data-diode
A simple data diode application built on seL4 enables a unidirectional communication between external and internal network.

## Folder Structure
- `include` folder contains the header files for data diode application.
- `src` folder contains the implementation of the function declaration in header files.
- `uppaal` folder contains the model file of data diode in timed automata, executable by the tool Uppaal and the instrcutions to model check this model.
- `isabelle` folder contains an Isabelle/HOL model of the data diode with machine-checked proofs of the secrecy and noninterference properties, as a comparison with the uppaal model.
- The remaining files include the C files for each protection domain implementation, the system description file `datadiode.system`, the `Makefile` to build and run the system, and `inject.py` — the host-side traffic driver that feeds frames into the outer NIC and checks the inner NIC over QEMU virtio-net.

# Setup Development Enviroment
## Microkit SDK
### Download a prebuilt
Download a prebuilt source suitable for you machine from [Microkit manual](https://docs.sel4.systems/projects/microkit/setting-up.html).

Update the MICROKIT_SDK in the [Makefile](Makefile) with your SDK directry.

### Build from source (recommended)
It is recommended for people who will be contributing to Microkit or people who are keen on latest version of Microkit. 

In the following, we list a step by step guide of building the microkit SDK on a Mac machine with **MacOS Sequoia** on **Apple M4 Pro chip**.
If you are using a different platform, please visit the provided links for more options.

#### Step 1: Install dependencies
- Following instructions from Microkit's [Developer Guide](https://github.com/seL4/microkit/blob/main/DEVELOPER.md), with Homebrew package manager, install the dependencies.

```bash
curl https://sh.rustup.rs -sSf | sh
brew tap riscv-software-src/riscv
brew install riscv-tools
brew install pandoc cmake dtc ninja libxml2 python@3.12 coreutils texlive make qemu
```
- Install nix (more [installation options](https://nixos.org/download/))
```
sh <(curl --proto '=https' --tlsv1.2 -L https://nixos.org/nix/install)
```

#### Step 2: Clone seL4 `microkit` branch
```
git clone https://github.com/seL4/seL4.git
git checkout microkit
``` 

#### Step 3: Clone Microkit sources
```
git clone git@github.com:seL4/microkit.git
```

#### Step 4: Build Microkit SDK
- Navigate to Microkit source folder
```
cd microkit
```

- Initiate virtual enviroment
```
python3.12 -m venv pyenv
./pyenv/bin/pip install --upgrade pip setuptools wheel
./pyenv/bin/pip install -r requirements.txt
```
- Start a nix shell
```
nix develop
```
You might need to pass in commands to enable some features:
```
nix develop --extra-experimental-features nix-command --extra-experimental-features flakes
```
- Building the SDK from source
```
./pyenv/bin/python build_sdk.py --sel4=<path to sel4>

```
The SDK will be in the `release/`

### Set enviroment variable
```
export MICROKIT_SDK=<path to SDK>
```
For example, the newly built SDK will be in the directory
```microkit/release/microkit-sdk-2.0.1-dev```

## Compilation toolchain
Microkit SDK is developped with `aarch64-none-elf-` toolchain, while a list of other options can be found on [Arm GNU Toolchain](https://developer.arm.com/downloads/-/arm-gnu-toolchain-downloads).

Download [`aarch64-none-elf`](https://developer.arm.com/-/media/Files/downloads/gnu/12.2.rel1/binrel/arm-gnu-toolchain-12.2.rel1-darwin-arm64-aarch64-none-elf.tar.xz?rev=c5523a33dc7e49278f2a943a6a9822c4&hash=6DC6989BB1E6A9C7F8CBFEAA84842FA1) for macOS Apple Silicon/AArch64.

```
tar -xz arm-gnu-toolchain-12.2.rel1-darwin-arm64-aarch64-none-elf.tar.xz
export PATH="<path to toolchain>:$PATH"
export TOOLCHAIN=aarch64-none-elf
```
Where `path to toolchain` points to a directory such as `~/arm-gnu-toolchain-12.2.rel1-darwin-arm64-aarch64-none-elf/bin`

# Build
```
cd data-diode
mkdir build
make build
```

# Clean and rebuild
```
make clean
make build
```

# Traffic source

The three protection domains — `eth_outer` (Low), `ddiode`, `eth_inner`
(High) — are driven by **real network traffic** from two emulated
QEMU virtio-net devices (data-diode#4); there is no in-guest traffic
simulator. `eth_outer`/`eth_inner` each bind their own NIC through the
self-contained `src/virtio_net.c` driver, and `inject.py` (run on the
host) sends frames into the outer NIC and observes the inner NIC:

- foreign-destination frames injected on `eth_outer` are forwarded across
  the diode and emerge on `eth_inner`;
- ARP/ICMP-echo addressed to `eth_outer` are answered locally;
- a frame injected on the inner NIC never reaches the outer NIC — the
  diode's one-way property.

# Run
```
make run
```