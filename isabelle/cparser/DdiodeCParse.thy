theory DdiodeCParse
  imports "CParser.CTranslation"
begin

text \<open>
  Runs the seL4/Trustworthy-Systems C-to-Isabelle parser on the diode drain
  loop (see \<open>ddiode_min.c\<close>).  \<open>install_C_file\<close> parses the C into a
  deeply-embedded Simpl program over a typed-heap state record, and
  automatically derives a frame ("modifies") specification.

  This is the concrete trial behind challenge C1 in \<open>../Readme.md\<close>.  It is NOT
  part of the main \<open>DataDiode\<close> session — it needs the l4v C-parser session,
  which is external; see \<open>README.md\<close> in this directory for how to build it.
\<close>

install_C_file "ddiode_min.c"

text \<open>The generated Simpl body of the loop (the parsed model):\<close>
thm ddiode_min_global_addresses.diode_drain_body_def

text \<open>The automatically derived frame specification: the function modifies only
  the two channel buffers and the two ring indices.\<close>
thm ddiode_min.diode_drain_modifies

end
