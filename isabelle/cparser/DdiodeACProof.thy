theory DdiodeACProof
  imports "AutoCorres.AutoCorres"
begin

install_C_file "ddiode_min.c"
autocorres "ddiode_min.c"

context ddiode_min begin

text \<open>Safety property on the AUTOCORRES-GENERATED monadic model diode_drain':
  the two ring indices always stay below BUFFER_MAX (0x400 = 1024) -- exactly
  the invariant the parser's automatically-inserted Guard checks rely on, i.e.
  spatial memory safety of the loop.  Linked to the C by diode_drain'_ac_corres.\<close>

lemma diode_index_bounds:
  "\<lbrace> \<lambda>s. outer_output_index_'' s < 0x400 \<and> inner_input_index_'' s < 0x400 \<rbrace>
     diode_drain'
   \<lbrace> \<lambda>_ s. outer_output_index_'' s < 0x400 \<and> inner_input_index_'' s < 0x400 \<rbrace>"
  unfolding diode_drain'_def
  apply (subst whileLoop_add_inv
      [where I="\<lambda>_ s. outer_output_index_'' s < 0x400 \<and> inner_input_index_'' s < 0x400"
         and M="\<lambda>_. (0::nat)"])
  by (wp; clarsimp simp: word_less_nat_alt; unat_arith)

end
end
