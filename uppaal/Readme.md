We modeled the simple data diode application using Timed Automata formalism provided by the tool UPPAAL.

## Rationale
1. We've abstracted (perhaps oversimplified) away the interaction between hardware and the system to reduce system state space and focus on the key purpose of modeling information flow in software components;

2. The model is manually built from the C implementations of the protection domains. A lot of details have been abstracted away, but the model is faithful to the orchestration of inter-system communication and the internal data flow.

## Instructions to Model-Check This Model
- Download UPPAAL5.0 (or the latest version) for your OS from its official website: https://uppaal.org
- Register for a free academic license: https://uppaal.veriaal.dk/academic.html
- Follow [the instructions](https://uppaal.org/downloads/#installation-instructions) to install the tool
- Clone this repo

    ```bash
    git clone git@github.com:fiducia-lang/data-diode.git
    ```
- Load this model (queries are included) into UPPAAL tool, using `File -> Open System` option.
- The rest is easy to follow from the graphical interface.

## Properties we check
1. Secrecy of internal data
```
E<> ExtNetwork.observer.src == InnerEther.mac
```
This property says there exists a scenario where an observer (which could be an attacker) can see a packet from the internal network.

This property should be `Not satisfied` since the data diode application should guarantee that only one-way communication is allowed, from external network to internal network, not vice versa.