import KnuthConjecture.LowerBound.Triple9

set_option autoImplicit false

theorem Min11.case9 {σ : State145} (h : Min11 σ) : False := by
  obtain ⟨m,d,e,a,b,c,f⟩ := C9.firstFork h
  exact f.close9 h (fun g hg => g.base9 hg) C9.Fork.triple9 C9.Fork.vars9

theorem hStep11 : HStep11 :=
  fun _ inst bad ih => Min11.case9 ⟨inst,bad,ih⟩

theorem main11 : HMain11 := main11_of_step hStep11

theorem size_ge_3n_11_GMOD3_B2 (sign : Nat → Bool) (n : Nat)
    (C : B2Circuit) (r : Nat) (hwf : C.WF)
    (hcorrect : ∀ x, C.output x = GMOD3 sign r (List.range n) x) :
    C.gates.length + 11 ≥ 3 * n :=
  size_ge_3n_11_GMOD3_B2_of_main main11 sign n C r hwf hcorrect
