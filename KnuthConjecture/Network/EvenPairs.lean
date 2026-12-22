import KnuthConjecture.Network.CoupledPorts

set_option autoImplicit false

/-! # Two private pairs would share the same sum -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}


private theorem private_test (s t l r a b u v : Bool) (hs : s = true ∨ t = true)
    (ht : a = true ∨ b = true)
    (test : ∀ d, Distinguishes true
      (onCube (firstCode s t l r) d true) (onCube (secondCode a b u v) d true)) :
    s = true ∧ t = true ∧ a = true ∧ b = true := by
  obtain ⟨eq, eq'⟩ := paired_changes (test false) (test true)
  subst t b
  have one := hs.elim id id
  have two := ht.elim id id
  exact ⟨one, one, two, two⟩

namespace TwinPivot
variable {f : Wiring} {g A B : Box} {u w : Nat}
variable {c e d l : Nat} {s : Row}
variable (h : TwinPivot σ n a q t p r m k f)
include h


local notation "τ₀" => cut11 σ t p false

theorem same_pair (pack : Packed n) (hp : PrivateFour τ₀ k a i j l w A B) :
    Same σ.Dom (fun x => xor (n.v x i) (n.v x j)) (fun x => xor (n.v x l) (n.v x w)) := by
  refine ((h.signed hp.mem₁).xor (h.signed hp.mem₂)).trans (Same.trans
    (Same.of_phase (b := true) ?_) ((h.signed hp.mem₃).xor (h.signed hp.mem₄)).symm)
  intro x hx
  obtain ⟨_,_,_,other⟩ := (h.obstruction pack (t x)).quartet hp.mem₁ ⟨_,hp.gate,hp.conj,hp.gq⟩
    (.inr ⟨_,_,hp.gate,hp.conj,hp.mem₁,hp.mem₂,by have := hp.nd;simp at this;exact this.1.1,hp.gq,hp.gr⟩)
  have full := h.full (t x)
  have hf := (h.full false).four full hp.group other
  have eq := hf.negative x ((full.dom x).mpr ⟨hx,rfl⟩)
  have bit (e) (he : e ∈ [a j,a l,a w,a i]) :
      signBit (cut11 σ t p (t x)) x e = signBit σ x e := by
    simp [signBit,xorDir,full.signs _ (hf.real he)]
  rw [bit _ (by simp),bit _ (by simp),bit _ (by simp),bit _ (by simp)] at eq
  rw [eq]
  simp [Bool.xor_comm]

theorem no_four (pack : Packed n) (hp : PrivateFour τ₀ k a i j l w A B) : False := by
  have nd := hp.nd
  simp at nd
  have one : PairedAt k A i j :=
    ⟨hp.gate,hp.conj,hp.mem₁,hp.mem₂,nd.1.1,hp.gq,hp.gr⟩
  have two : PairedAt k B l w :=
    ⟨hp.other,hp.second,hp.mem₃,hp.mem₄,nd.2.2,hp.ti,hp.tj⟩
  obtain ⟨s₁,s₂,l₁,l₂,_,_,some₁,make₁,v₁⟩ := h.pair_bits pack one
  obtain ⟨s₃,s₄,l₃,l₄,_,_,some₂,make₂,v₂⟩ := h.pair_bits pack two
  have test := h.tests (F := firstCode s₁ s₂ l₁ l₂) (G := secondCode s₃ s₄ l₃ l₄)
    pack hp.group hp.mem₁ ⟨_,hp.gate,hp.conj,hp.gq⟩ (.inr ⟨_,_,one⟩)
    (hp.outputs (h.eq false)) v₁ v₂
  obtain ⟨h₁,h₂,h₃,h₄⟩ := private_test _ _ _ _ _ _ _ _ some₁ some₂ test
  obtain ⟨e,d,g,hs,ei,dj,_⟩ := make₁ h₁ h₂
  obtain ⟨α,β,T,ht,fa,fb,_⟩ := make₂ h₃ h₄
  have ha := (ht.left.aux h.row h.fit.run.lin).1
  have hb := (ht.right.aux h.row h.fit.run.lin).1
  have eq := h.same_pair pack hp
  have swing := h.swings pack ht.left
  by_cases he : d ∈ r → e ∈ r
  · have hc := h.single_coupled pack hs hp.mem₂ dj hp.degree₂
    obtain ⟨_,sw⟩ := h.switch pack hs hc he
    exact sw.no_partner ht ha hb swing
      (fun e => nd.2.1.1 (Option.some.inj (dj.symm.trans (e ▸ fa))))
      (fun e => nd.2.1.2 (Option.some.inj (dj.symm.trans (e ▸ fb)))) eq
  have hc := h.single_coupled pack hs.swap hp.mem₁ ei hp.degree₁
  obtain ⟨_,sw⟩ := h.switch pack hs.swap hc (fun e => (he fun _ => e).elim)
  exact sw.no_partner ht ha hb swing
    (fun e => nd.1.2.1 (Option.some.inj (ei.symm.trans (e ▸ fa))))
    (fun e => nd.1.2.2 (Option.some.inj (ei.symm.trans (e ▸ fb))))
    ((Same.of_eq (fun _ _ => Bool.xor_comm _ _)).trans eq)

end TwinPivot
#print axioms TwinPivot.no_four
end KnuthNet
