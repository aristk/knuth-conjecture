import KnuthConjecture.Network.BlockPaths

set_option autoImplicit false

/-! # All changes of the free signs pass through the common gate -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


namespace Inlet
variable (h : Inlet σ τ n a q t p b g H m f u i j A B e)
include h

local notation "π" => triple τ u (a i) (a j)
local notation "F" => ThreeFiber σ t u (a i) (a j)

theorem quiet (hf : F x y) (l : Nat) (hl : l ∈ ports n.U H n.o)
    (hi : f l ≠ some i) (hj : f l ≠ some j) : n.v x l = n.v y l := by
  obtain ⟨hl',hu⟩ := mem_ports.mp hl
  cases eq : f l with
  | none =>
    rcases h.marks _ hl' eq with rfl | rfl
    · exact h.value.agree hf.left hf.right hf.side
    exact (h.fit.run.chain.sep hu (mem_ids.mpr ⟨_,h.gate,rfl⟩)).elim
  | some r =>
    let z := xorDir x y
    have hz : Shift σ z := difference_direction hf.left hf.right
    have ht := h.face.on_plane hz (by rw [show z = xorDir x y from rfl,h.linear.map_xor,hf.side,Bool.xor_self])
    have tx := base τ
    have ty := dom_translate tx ht
    have hf' : F τ.x0 (xorDir τ.x0 z) := by
      refine ⟨h.face.sub.dom _ tx,h.face.sub.dom _ ty,
        ((h.face.dom _).mp tx).2.trans ((h.face.dom _).mp ty).2.symm,?_⟩
      intro c hc off
      simp [z,xorDir,hf.rest _ hc off]
    have eq' : m.v τ.x0 r = m.v (xorDir τ.x0 z) r := by
      refine h.run.enclosed (fun l => l = i ∨ l = j) ?_ tx ty ?_ r (h.arrives _ hl _ eq) ?_
      · rintro L hl c hc (rfl | rfl)
        · exact (h.reader.1 (List.mem_flatten.mpr ⟨_,hl,hc⟩)).elim
        exact ((Net.private_reader h.mounted.right h.mounted.second h.new h.bj).1
          (List.mem_flatten.mpr ⟨_,hl,hc⟩)).elim
      · intro w hw hn
        rw [h.value']
        exact h.exterior hf' w hw (not_or.mp hn).1 (not_or.mp hn).2
      rintro (rfl | rfl)
      · exact hi eq
      exact hj eq
    rw [h.value'] at eq'
    have hm := (h.routed _ hl' _ eq).agree tx ty eq'
    have aff := h.fit.atoms.affine h.fit.run.lin h.fit.run.holds _ hu
    have hs := aff.steady hz hf'.left hm x hf.left
    rw [show xorDir x z = y by funext l;simp [z,xorDir]] at hs
    exact hs

theorem internal (k : Inlet σ τ n a q t p b g H m f u j i A B c)
    (route : Continuation g H f i) (hc : C ∈ H) (ne : C ≠ A)
    (hr : C.reads w) (inside' : inside f g.dst i j w) : inside f g.dst i j C.dst := by
  rcases inside' with rfl | hi | hj
  · obtain ⟨T,ht,tg,ti⟩ := route
    rw [(h.sole ht tg).only _ (h.subG hc) hr]
    exact .inr (.inl ti)
  · exact .inr (.inl (h.through hc ne hr hi).1)
  exact .inr (.inr (k.through hc ne hr hj).1)

theorem agree (k : Inlet σ τ n a q t p b g H m f u j i A B c)
    (route : Continuation g H f i) (hf : F x y) {v : Bits}
    (init : ∀ l ∈ n.U, v l = n.v x l) (head : v A.dst = n.v y A.dst)
    (same : ∀ C ∈ H, Unchanged C v (n.v y)) : v n.o = n.v y n.o := by
  refine h.chain.on_ports.observe (inside f g.dst i j) ?_ ?_ ?_
  · intro l hl hn
    obtain ⟨ne,off⟩ := not_or.mp hn
    obtain ⟨hr,hu⟩ := mem_ports.mp hl
    have hu' := (List.mem_cons.mp hu).resolve_left ne
    rw [init _ hu']
    exact h.quiet hf l (mem_ports.mpr ⟨hr,hu'⟩) (not_or.mp off).1 (not_or.mp off).2
  · intro C hc notin step
    by_cases ne : C = A
    · exact ne ▸ head
    have back (l) (hr : C.reads l) : v l = n.v y l :=
      step _ hr (fun e => notin (h.internal k route hc ne hr e))
    exact same _ hc (back _ (.inl rfl)) (back _ (.inr rfl))
  exact not_or.mpr ⟨fun eq => by have := h.out;rw [eq,h.marked] at this;contradiction,
    not_or.mpr ⟨h.no_out,k.no_out⟩⟩

theorem test (k : Inlet σ τ n a q t p b g H m f u j i A B c)
    (route : Continuation g H f i) (hf : F x y) (eq : n.v x A.dst = n.v y A.dst) :
    target σ x = target σ y := by
  apply h.fit.run.result.agree hf.left hf.right
  refine h.agree k route hf (fun _ _ => rfl) eq ?_
  intro C hc ha hb
  obtain ⟨_,he⟩ := Box.table (h.fit.run.sound _ (h.subG hc))
  exact he.agree hf.left hf.right (by rw [ha,hb])

end Inlet
end KnuthNet
