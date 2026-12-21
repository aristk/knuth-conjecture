import KnuthConjecture.Network.AcrossFour

set_option autoImplicit false

/-! # The quartet test in an unchanged network on two parallel sections -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}


variable {f : Wiring} {g A B : Box} {u w : Nat}
variable {c e d l : Nat} {s : Row}

def TwinCode (σ : State145) (n : Net) (t : Sig) (u i j l : Nat) (A : Box)
    (F : SignalCode) : Prop :=
  Same σ.Dom (n.port A.dst) (fun v =>
    F (t v) (signBit σ v u) (signBit σ v i) (signBit σ v j) (signBit σ v l))

theorem Obstructed.quartet (h : Obstructed σ n a) (hi : i ∈ n.X) (ha : AndInput n i)
    (hd : n.d i = 2 ∨ ∃ j A, PairedAt n A i j) :
    ∃ u v w, IndependentFour σ u v w (a i) := by
  by_cases two : n.d i = 2
  · obtain ⟨_,hg,hc,gi⟩ := ha
    obtain ⟨_,_,_,hc⟩ := h.block hi hg hc gi
    obtain ⟨_,_,_,rep⟩ := hc.repeat two
    obtain ⟨_,_,_,_,_,_,_,sp⟩ := rep.some_splice
    exact ⟨_,_,_,sp.independent⟩
  obtain ⟨j,A,ha,hc,_,hj,ne,ai,aj⟩ := hd.resolve_left two
  obtain ⟨di,dj⟩ := (h.same_degree ha hc hi hj ne ai aj).resolve_right (fun e => two e.1)
  obtain ⟨_,_,_,hb⟩ := h.block hi ha hc ai
  obtain ⟨_,_,_,pf⟩ := hb.private_four di hj ne.symm aj dj
  exact ⟨_,_,_,pf.group⟩

namespace TwinPivot
variable (h : TwinPivot σ n a q t p r m k f)
include h

theorem tests {F G : SignalCode} (pack : Packed n)
    (hf : IndependentFour (cut11 σ t p false) u i j (a l))
    (hl : l ∈ k.X) (al : AndInput k l) (dl : k.d l = 2 ∨ ∃ e A, PairedAt k A l e)
    (out : TwoOutputs k a [u,i,j,a l] A B)
    (ha : TwinCode σ n t u i j (a l) A F) (hb : TwinCode σ n t u i j (a l) B G)
    (b : Bool) : Distinguishes true (onCube F b true) (onCube G b true) := by
  have he := h.eq b
  have hf' : IndependentFour (cut11 σ t p b) u i j (a l) := by
    obtain ⟨_,_,_,other⟩ := (h.obstruction pack b).quartet hl al dl
    exact (h.full false).four (h.full b) hf other
  have len : 4 < (cut11 σ t p b).Re.length := by
    rw [← (h.full b).perm.length_eq]
    have := h.six
    have := h.span.length
    have := h.read_count
    omega
  intro d e c s r' y' eq1 eq2
  obtain ⟨x,y,hx,hy,rest,xi,xj,xl,yi,yj,yl,same⟩ :=
    hf'.realize he.inst len d e c s r' y'
  apply same
  obtain ⟨P,rows,no,mem,step⟩ := out
  refine he.fit.run.observe P rows hx hy (fun v hv np =>
    (he.reads _ hv).2.agree hx hy (rest _ (he.read_real (List.mem_map_of_mem hv))
      (fun e => np (mem _ hv e)))) ?_ no
  intro C hc nc v cv pv
  have bit (x : Bits) (i') (hm : i' ∈ [u,i,j,a l]) :
      signBit σ x i' = signBit (cut11 σ t p b) x i' := by
    simp [signBit,xorDir,(h.full b).signs _ (hf'.real hm)]
  obtain ⟨old,tx⟩ := ((h.full b).dom _).mp hx
  obtain ⟨old',ty⟩ := ((h.full b).dom _).mp hy
  rw [h.value']
  rcases step C hc nc v cv pv with rfl | rfl
  · apply ha.agree old old'
    rw [tx,ty,bit _ u (by simp),bit _ i (by simp),bit _ j (by simp),bit _ (a l) (by simp),
      bit y u (by simp),bit y i (by simp),bit y j (by simp),bit y (a l) (by simp),
      hf'.fourth_eq hx,hf'.fourth_eq hy,xi,xj,xl,yi,yj,yl]
    exact eq1
  apply hb.agree old old'
  rw [tx,ty,bit _ u (by simp),bit _ i (by simp),bit _ j (by simp),bit _ (a l) (by simp),
    bit y u (by simp),bit y i (by simp),bit y j (by simp),bit y (a l) (by simp),
    hf'.fourth_eq hx,hf'.fourth_eq hy,xi,xj,xl,yi,yj,yl]
  exact eq2

end TwinPivot
end KnuthNet
