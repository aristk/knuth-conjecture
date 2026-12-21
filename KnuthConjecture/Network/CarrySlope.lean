import KnuthConjecture.Network.CarryTable

set_option autoImplicit false

/-! # Affine dependence of the partner on the two free signs -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


variable {T' : Box} {P' : Settings} {r' s' δ θ : Bool} {L' R' : Bool → Bool}

theorem _root_.KnuthChart.Motion.scale (h : Motion σ t i u z)
    (ht : BoolLinearForm t) (hs : BoolLinearForm s) (b : Bool) :
    ∃ w, Shift σ w ∧ t w = false ∧ w i = b ∧ s w = (s z && b) ∧
      ∀ l ∈ σ.Re, l ≠ i → l ≠ u → w l = false := by
  cases b
  · exact ⟨_,Shift.origin σ,ht.zero,rfl,by rw [hs.zero,Bool.and_false],fun _ _ _ _ => rfl⟩
  exact ⟨_,h.shift,h.fixed,h.first,by simp,h.rest⟩

def Layout (σ : State145) (t : Sig) (u i j : Nat) (π : Bool) (s : Sig) (X Y : Bool) : Prop :=
  ∀ x, σ.Dom x → ∃ e, s x = slopeBit X Y e (mismatch σ π i x) (mismatch σ π j x) ∧
    ∀ a b, ∃ y, ThreeFiber σ t u i j x y ∧ mismatch σ π i y = a ∧ mismatch σ π j y = b ∧
      s y = slopeBit X Y e a b

namespace CarryCode
variable (h : CarryCode σ τ n a q t p b g H m f u i j A B e c T' P' s δ θ L' R')
include h

local notation "π" => triple τ u (a i) (a j)
local notation "F" => ThreeFiber σ t u (a i) (a j)
local notation "α" => mismatch σ π (a i)
local notation "β" => mismatch σ π (a j)
local notation "χ" => fun x => xor (t x) b

theorem flat (inside : ∀ l, g.reads l → l ≠ q → l ∈ n.U) (hb : Balanced σ) (hu : u ∉ n.X.map a) (pair : OnPair H q j)
    (hz : Motion σ t (a j) u z) : s σ.x0 = s (xorDir σ.x0 z) := by
  obtain ⟨C,hc,cc,_,cj⟩ := pair
  obtain ⟨w,gw,wn,eq⟩ := h.input
  have hw := inside w gw wn
  have ne : w ≠ j := by
    rintro rfl
    have := h.and_unique h.right h.gate h.conj gw (h.subG hc) cc cj
    exact h.gone (this ▸ hc)
  have single := (h.ports hb _ (h.subG hc) cc _ h.right cj).1
  have nr := (Net.private_reader h.right single (h.subG hc) cj).1
  have hx := base σ
  have hy := dom_translate hx hz.shift
  apply eq.agree hx hy
  refine h.fit.run.other_wires h.right nr hx hy ?_ _ hw ne
  intro l hl neq
  have nc := nonconstant h.inst (by have := h.big;omega)
  have zero := hz.rest _ (h.read_real (List.mem_map_of_mem hl))
    (fun e => neq (h.reads.injective h.opt nc hl h.right e))
    (fun e => hu (List.mem_map.mpr ⟨_,hl,e⟩))
  exact (h.reads _ hl).2.agree hx hy (by simp [coord,xorDir,zero])

theorem layout : ∃ X Y, Layout σ t u (a i) (a j) π s X Y ∧
    (Balanced σ → u ∉ n.X.map a → OnPair H q j → Y = false) := by
  have mob := h.face.mobile h.mounted.direct
  obtain ⟨z,hz⟩ := mob.left
  obtain ⟨w,hw⟩ := mob.right
  obtain ⟨l',gl,ln,he⟩ := h.input
  by_cases hc : l' ∈ n.U
  case neg =>
    have const (x y) (hf : F x y) : s x = s y :=
      he.agree hf.left hf.right (h.quiet_partner h.other h.start h.route h.next h.prev h.top gl hc hf)
    refine ⟨false,false,?_,fun _ _ _ => rfl⟩
    intro x hx
    refine ⟨s x,by simp [slopeBit],?_⟩
    intro a b
    obtain ⟨y,hy,ay,by'⟩ := h.face.choose_pair h.mounted.direct hx π a b
    exact ⟨_,hy,ay,by',by simp [slopeBit,const _ _ hy]⟩
  have inside (v) (gv : g.reads v) (vn : v ≠ q) : v ∈ n.U :=
    (gl.pair h.arg ln gv).elim (fun e => e.symm ▸ hc) (fun e => (vn e).elim)
  obtain ⟨l,hl,eq⟩ := h.fit.atoms.affine h.fit.run.lin h.fit.run.holds _ hc
  obtain ⟨r,hr⟩ := (he.trans eq).phase
  refine ⟨l z,l w,?_,?_⟩
  · intro x hx
    let d := slopeBit (l z) (l w) (s x) (α x) (β x)
    refine ⟨d,by simp [d,slopeBit],?_⟩
    intro a' b'
    obtain ⟨z',tz,ez,zi,lz,rz⟩ := hz.scale h.linear hl (xor (α x) a')
    obtain ⟨w',tw,ew,wj,lw,rw'⟩ := hw.scale h.linear hl (xor (β x) b')
    have hy := dom_translate hx (tz.add tw)
    refine ⟨_,⟨hx,hy,?_,?_⟩,?_,?_,?_⟩
    · rw [h.linear.map_xor,h.linear.map_xor,ez,ew];simp
    · intro l hl off
      simp at off
      simp [xorDir,rz _ hl off.2.1 off.1,rw' _ hl off.2.2 off.1]
    · have undo (s v p a : Bool) : xor (xor s (xor v (xor (xor (xor s v) p) a))) p = a := by
        decide +revert
      simp only [mismatch,signBit,xorDir,zi,rw' _ mob.real.2.1 mob.distinct.2.2 mob.distinct.1,
        Bool.xor_false,undo]
    · have undo (s v p a : Bool) : xor (xor s (xor v (xor (xor (xor s v) p) a))) p = a := by
        decide +revert
      simp only [mismatch,signBit,xorDir,wj,rz _ mob.real.2.2 mob.distinct.2.2.symm mob.distinct.2.1,
        Bool.false_xor,undo]
    have id (r v X Y a b c e : Bool) :
        xor r (xor v (xor (X && xor a c) (Y && xor b e))) =
          slopeBit X Y (slopeBit X Y (xor r v) a b) c e := by decide +revert
    unfold d
    rw [hr _ hy,hl.map_xor,hl.map_xor,lz,lw,hr _ hx]
    exact id _ _ _ _ _ _ _ _
  intro hb hu pair
  have same := h.flat inside hb hu pair hw
  rw [hr _ (base σ),hr _ (dom_translate (base σ) hw.shift),hl.map_xor] at same
  cases e : l w <;> simp [e] at same ⊢

end CarryCode
end KnuthNet
