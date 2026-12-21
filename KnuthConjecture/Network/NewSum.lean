import KnuthConjecture.Network.TwinSelector

set_option autoImplicit false

/-! # Ruling out shared sums after a change of conjunction inputs -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}


variable {f : Wiring} {g A B : Box} {u w c d e : Nat}

def Swings (σ : State145) (n : Net) (e : Nat) : Prop :=
  ∃ x y, σ.Dom x ∧ σ.Dom y ∧ (∀ i ∈ n.X, n.v x i ≠ n.v y i) ∧ n.v x e ≠ n.v y e

theorem Swings.not_la (hs : Swings σ n e) (ha : AndInput n e)
    (run : Runs σ.Dom (target σ) n) : ¬LA n := by
  obtain ⟨x,y,hx,hy,hi,ne⟩ := hs
  obtain ⟨g,hg,hc,he⟩ := ha
  rintro ⟨w,hw,hin,_⟩
  have eq := hw.diff run hx hy (fun i hm => by simp [hi _ hm,hin _ hm]) e
    (run.chain.cover _ (he.refs hg _))
  have zero : w e = false := by
    obtain ⟨a,b⟩ := (hw.gates _ hg).2 hc
    rcases he with e|e <;> simp [e,a,b]
  exact ne (bxor_false145 (eq.trans zero))

theorem TwinPivot.swings (h : TwinPivot σ n a q t p r m k f) (pack : Packed n)
    (hc : Correction n q r i e) : Swings σ n e := by
  let τ := cut11 σ t p false
  obtain ⟨z,hz,hf⟩ := balanced_flip (h.eq false).fit.inst (h.balanced_after pack false)
  have old := (h.sub false).dom
  have hx := old _ (base τ)
  have hy := old _ (dom_translate (base τ) hz)
  have diff (i) (hi : i ∈ n.X) : n.v τ.x0 i ≠ n.v (xorDir τ.x0 z) i := by
    have eq := h.reads.delta (Shift.lift hz old) hx _ hi
    rw [hf _ ((h.full false).perm.mem_iff.mp (h.read_real (List.mem_map_of_mem hi)))] at eq
    exact fun e => by rw [e,Bool.xor_self] at eq;contradiction
  refine ⟨_,_,hx,hy,diff,fun he => ?_⟩
  have eq := (hc.signal h.fit.run).symm.agree hx hy he
  have qeq : n.v τ.x0 q = n.v (xorDir τ.x0 z) q := (h.fixed false).eq (base τ)
    (dom_translate (base τ) hz)
  exact diff _ hc.input (by simpa [qeq] using eq)

structure NewSum (σ : State145) (n : Net) (a : Nat → Nat) (k : Net) (c i j : Nat) : Prop
    extends MainCase σ n a where
  run' : Runs σ.Dom (target σ) k
  reads' : Reads σ k a
  ports' : AndPorts k
  fee : k.price = n.price
  aux : c ∈ k.Y
  left : i ∈ k.X
  right : j ∈ k.X
  ne : i ≠ j
  val : Same σ.Dom (k.port c) (fun v => xor (k.v v i) (k.v v j))

namespace NewSum
variable (h : NewSum σ n a k c i j)
include h

theorem private_sum (hs : Swings σ k e) (ha : AndInput k e) : k.d c ≤ 2 := by
  apply Nat.le_of_not_gt
  intro hi
  have src : Sources σ.Dom (Input σ) k :=
    ⟨fun i hi => ⟨_,⟨a i,(h.reads' _ hi).1,rfl⟩,(h.reads' _ hi).2⟩⟩
  have ho : Opt σ.Dom (target σ) (Input σ) k :=
    ⟨h.run',src,fun t ht hs => h.fee.symm ▸ h.opt.low _ ht hs⟩
  obtain ⟨m,hm,hb,pm,mv,_,gl⟩ := ho.tidy_track
    (nonconstant h.inst (by have := h.big;omega)) h.run'.holds
  have read : Reads σ m a := fun e he => by
    rw [Net.port,mv]
    exact h.reads' e (gl.inputs ▸ he)
  have eq : Equality σ m a :=
    ⟨h.inst,h.large,by rw [pm,h.fee];exact h.price,hm,hb,read,h.lowerIH,h.rankIH⟩
  have main : MainCase σ m a := by
    refine ⟨eq,h.below,h.big,h.index,h.free,?_,?_⟩
    · intro sy
      obtain ha' | ⟨_,w,hw,hin,ans⟩ := sy.classify hm.run read h.inst (by have := h.index;omega)
      · have := ha'.limit h.inst
        have := h.big
        omega
      have hh : Swings σ m e := by unfold Swings;rw [gl.inputs,mv];exact hs
      exact hh.not_la (by unfold AndInput;rw [gl.gates];exact ha) hm.run ⟨w,hw,hin,ans⟩
    intro _ A hA ac x hx ax
    rw [gl.degree (List.mem_append_left _ hx),gl.inputs]
    exact h.ports' A (gl.gates ▸ hA) ac _ (gl.inputs ▸ hx) ax
  have hy := gl.keep _ h.aux hi
  apply main.no_pair_sum hy (by rw [gl.degree (List.mem_append_right _ hy)];exact hi)
    (gl.inputs.symm ▸ h.left) (gl.inputs.symm ▸ h.right) h.ne
  rw [Net.port,mv]
  exact h.val

theorem avoids (hs : Swings σ k e) (ha : AndInput k c) (he : e ∈ k.Y)
    (hd : d ∈ k.Y) (ne : e ≠ d) (ce : c ≠ e) (cd : c ≠ d)
    (hg : g ∈ k.G) (gc : g.conj = true) (ge : g.reads e) (gd : g.reads d)
    (val : Same σ.Dom (k.port d) (fun v => xor (k.v v e) (k.v v c))) : False := by
  let C : Box := ⟨g.dst,e,c,true⟩
  obtain ⟨H,L,hp,hq,hc⟩ := h.run'.chain.retarget (r := C) hg rfl
    (.inl (List.mem_append_right _ he)) (.inl (List.mem_append_right _ h.aux))
  let m := {k with G := H}
  have run : Runs σ.Dom (target σ) m := by
    refine ⟨h.run'.lin.program_ports _ _,h.run'.holds,h.run'.wide,hc,?_,h.run'.result⟩
    intro B hB
    rcases List.mem_cons.mp (hq.mem_iff.mp hB) with rfl | hl
    · exact Box.and_shift (g := g) (n := k) (t := k.port c) (h.run'.sound g hg) gc ge gd ne val
    exact h.run'.sound _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hl))
  have ports : AndPorts m := by
    intro B hb bc l hl bl
    rcases List.mem_cons.mp (hq.mem_iff.mp hb) with rfl | hb
    · rcases bl with eq | eq
      · exact (h.run'.lin.sep hl he eq).elim
      exact (h.run'.lin.sep hl h.aux eq).elim
    obtain ⟨one,rest⟩ := h.ports' _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hb)) bc _ hl bl
    refine ⟨?_,rest⟩
    rw [k.degree (List.mem_append_left _ hl),(refs_perm hp _).count_eq] at one
    rw [m.degree (List.mem_append_left _ hl),(refs_perm hq _).count_eq]
    change k.R.flatten.count l + (refs (C::L) k.o).count l = 1
    have le := h.run'.lin.sep hl he
    have ld := h.run'.lin.sep hl hd
    have lc := h.run'.lin.sep hl h.aux
    rcases Box.inputs ge gd ne with ⟨a,b⟩ | ⟨a,b⟩ <;>
      simpa [refs,List.count_cons,C,a,b,Ne.symm le,Ne.symm ld,Ne.symm lc] using one
  have fee : m.price = k.price := by simp [m,Net.price,Net.gates,hq.length_eq,hp.length_eq]
  have next : NewSum σ n a m c i j :=
    ⟨h.toMainCase,run,h.reads',ports,fee.trans h.fee,h.aux,h.left,h.right,h.ne,h.val⟩
  have bound := next.private_sum (e := e) hs ⟨C,hq.mem_iff.mpr List.mem_cons_self,rfl,.inl rfl⟩
  obtain ⟨A,hA,_,ac⟩ := ha
  have nt : A ≠ g := by
    rintro rfl
    exact (ge.pair gd ne ac).elim ce cd
  have old := (List.mem_cons.mp (hp.mem_iff.mp hA)).resolve_left nt
  have row := List.count_pos_iff.mpr (h.run'.lin.square.det.mem h.aux)
  have port := List.count_pos_iff.mpr (ac.refs old k.o)
  rw [m.degree (List.mem_append_right _ h.aux),(refs_perm hq _).count_eq] at bound
  change k.R.flatten.count c + (refs (C::L) k.o).count c ≤ 2 at bound
  simp [C,refs,Ne.symm ce] at bound
  omega

end NewSum
end KnuthNet
