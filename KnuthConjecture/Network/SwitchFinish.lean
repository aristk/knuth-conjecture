import KnuthConjecture.Network.SwitchExterior

set_option autoImplicit false

/-! # The saving of ten units on the blocked face -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {X : List Nat} {q i j p : Nat}
    {t : Sig} {b : Bool} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat} {G H : Program}
    {D : Domain} {s : Sig} {y₁ y₂ : Nat} {E : Domain} {e₁ e₂ : Nat} {δ ε θ ν : Bool} {S₁ : Sig}
    {M : Box} {y₀ : Nat} {α₁ β₁ γ₁ : Bool} {P₀ : Nat → Prop}

def reconnect (i j q : Nat) (θ : Bool) : Wiring :=
  fun l => if l = i then if θ then some q else none else if l = j then none else some l

theorem reconnect.short (hi : i ∈ X) (hj : j ∈ X) (ne : i ≠ j) (q : Nat) (θ : Bool) :
    (X.filterMap (reconnect i j q θ)).length + 2 ≤ X.length + θ.toNat := by
  have hj' := (List.mem_erase_of_ne ne.symm).mpr hj
  have perm := (List.perm_cons_erase hi).trans ((List.perm_cons_erase hj').cons _)
  rw [(perm.filterMap _).length_eq,perm.length_eq]
  have := List.length_filterMap_le (reconnect i j q θ) ((X.erase i).erase j)
  cases θ <;> simp [reconnect,ne.symm] at this ⊢ <;> omega

variable {P₀ : Nat → Prop}
namespace ExteriorProgram
variable (h : ExteriorProgram n P₀ i j G)
include h

theorem reconnect_trace (ha : i ∈ refs G n.o) (hb : j ∈ refs G n.o)
    (ss : Sound D v G) (varies : ¬Fixed D (wire v n.o)) (hq : q ∈ n.U)
    (use : Same D (wire v i) (fun x => θ && v x q)) (stop : Fixed D (wire v j))
    (off : θ = true → e ∉ refs G n.o) (ne : θ = true → q ≠ e)
    (sep : ∀ l ∈ n.U, l ∉ ids G) :
    ∃ H o, Chain n.U H o ∧ Sound D v H ∧ Same D (wire v n.o) (wire v o) ∧
      H.length + 2 ≤ G.length + θ.toNat ∧ (θ = true → e ∈ n.U → e ∉ refs H o) := by
  let X := i :: j :: n.U
  let T := ports X G n.o
  let V := n.U.filter (fun l => !(θ && l == e))
  let Q := T.filterMap (reconnect i j q θ)
  have route : Routes D v v T Q := by
    refine ⟨_,rfl,?_⟩
    intro l hl
    by_cases ei : l = i
    · subst l
      cases θ <;> simp [reconnect,signal] at use ⊢ <;> exact use
    by_cases ej : l = j
    · subst l
      rw [reconnect,ite_eq_right ei,ite_eq_left rfl]
      exact stop.same (Fixed.const D false)
    rw [reconnect,ite_eq_right ei,ite_eq_right ej]
    exact Same.refl _ _
  have sub : V ⊆ n.U := fun _ h => (List.mem_filter.mp h).1
  have arrive (l) (hl : l ∈ Q) : l ∈ V := by
    obtain ⟨d,hd,dl⟩ := List.mem_filterMap.mp hl
    obtain ⟨hr,hu⟩ := mem_ports.mp hd
    by_cases di : d = i
    · rw [reconnect,ite_eq_left di] at dl
      cases hh : θ <;> rw [hh] at dl <;> simp at dl
      subst l
      simp [V,hh,hq,ne hh]
    have dj : d ≠ j := by intro dj;rw [reconnect,ite_eq_right di,ite_eq_left dj] at dl;contradiction
    rw [reconnect,ite_eq_right di,ite_eq_right dj] at dl
    obtain rfl := Option.some.inj dl
    have old := ((List.mem_cons.mp ((List.mem_cons.mp hu).resolve_left di)).resolve_left dj)
    exact List.mem_filter.mpr ⟨old,by
      cases hh : θ
      · simp
      simp [show d ≠ e from fun eq => off hh (eq ▸ hr)]⟩
  obtain ⟨f,o,tr⟩ := h.chain.trace ss varies route arrive (fun _ hl => sep _ (sub hl))
  have fee := h.chain.fee h.live tr.action (Option.ne_none_iff_exists'.mpr ⟨_,tr.output⟩)
  rw [tr.input] at fee
  have len : Q.length + 2 ≤ T.length + θ.toNat :=
    reconnect.short (mem_ports.mpr ⟨ha,List.mem_cons_self⟩)
      (mem_ports.mpr ⟨hb,by simp⟩) h.ne q θ
  have clear (l) (hl : l ∈ n.U) : l ∉ ids (rewrite f G) := by
    intro hm
    obtain ⟨B,hb,rfl⟩ := mem_ids.mp hm
    obtain ⟨A,ha,im⟩ := List.mem_filterMap.mp hb
    exact sep _ hl (mem_ids.mpr ⟨_,ha,(Box.of_image im).2.2.1⟩)
  refine ⟨_,_,tr.chain.change (fun _ _ => @sub _) clear,tr.sound,tr.result,by
    change (rewrite f G).length + T.length + _ = _ at fee
    omega,?_⟩
  intro hh hu hr
  have hv := (List.mem_append.mp (tr.chain.cover _ hr)).resolve_right (clear _ hu)
  simp [V,hh] at hv

end ExteriorProgram

/-! ## Accounting for five internal gates and two removed occurrences -/

namespace ExteriorProgram
variable (h : ExteriorProgram n P₀ i j G)
include h

theorem price (run : Runs D s n) (ha : i ∈ refs G n.o) (hb : j ∈ refs G n.o)
    (short : G.length + 5 ≤ n.G.length) (hq : q ∈ n.U)
    (away : θ = true → e ∉ refs G n.o ∧ q ≠ e ∧ ∃ r, PrivateEnd n e r)
    (sub : ∀ x, E x → D x) (varies : ¬Fixed E S₁) (select : Bits → Bits)
    (dom : ∀ x, E x → D (select x)) (answer : ∀ x, E x → S₁ x = s (select x))
    (rest : ∀ x, E x → ∀ l ∈ n.U, P₀ l → n.v (select x) l = n.v x l)
    (use : Same E (fun x => n.v (select x) i) (fun x => θ && n.v x q))
    (stop : Fixed E (fun x => n.v (select x) j)) :
    ∃ m, Runs E S₁ m ∧ m.X = n.X ∧ (∀ l ∈ n.X, m.port l = n.port l) ∧ m.price + 7 ≤ n.price := by
  let v : Values := fun x l => if l ∈ n.U then n.v x l else n.v (select x) l
  have keep (l) (hl : l ∈ n.U) : wire v l = n.port l := by funext x;simp [wire,v,hl,Net.port]
  have step (l) (hl : l ∈ refs G n.o) (x) (hx : E x) : v x l = n.v (select x) l := by
    unfold v
    split
    next hu => exact (rest x hx l hu (h.exterior _ hl)).symm
    rfl
  have input (l) (hl : l ∈ ids n.G) : wire v l = (fun x => n.v (select x) l) := by
    funext x;simp [wire,v,show l ∉ n.U from fun he => run.chain.sep he hl]
  have sam := run.sample select dom answer
  have sound : Sound E v G := by
    intro C hc
    exact (sam.sound _ (h.sub hc)).change (step _ (Box.reads.refs (.inl rfl) hc _))
      (step _ (Box.reads.refs (.inr rfl) hc _)) (step _ (h.live _ hc))
  have same : Same E S₁ (wire v n.o) :=
    sam.result.trans (Same.symm (Same.of_eq (step _ (answer_ref _ _))))
  have sep (l) (hl : l ∈ n.U) : l ∉ ids G := by
    intro hm
    obtain ⟨_,hc,rfl⟩ := mem_ids.mp hm
    exact run.chain.sep hl (mem_ids.mpr ⟨_,h.sub hc,rfl⟩)
  have link : Same E (wire v i) (fun x => θ && v x q) := by
    rw [input _ h.first]
    exact use.trans (Same.of_eq fun x _ => by simp [v,hq])
  obtain ⟨H,o,ch,ss,eq,le,off⟩ := h.reconnect_trace (e := e) ha hb sound
    (fun hv => varies (same.fixed hv)) hq link (by rw [input _ h.second];exact stop)
    (fun he => (away he).1) (fun he => (away he).2.1) sep
  let m : Net := ⟨n.X,n.Y,n.R,H,o,v⟩
  have hm : Runs E S₁ m := ⟨run.lin.program_ports _ _,(run.holds.restrict sub).congr
    (fun l hl => Same.of_eq fun x _ => congrFun (keep _ (run.lin.rows _ hl)) x),
    run.wide,ch,ss,same.trans eq⟩
  have fee := hm.price
  have := run.price
  change m.price + 2 * n.R.length = n.X.length + n.R.flatten.length + H.length at fee
  have left (l) (hl : l ∈ n.X) := keep _ (List.mem_append_left n.Y hl)
  cases hv : θ
  · exact ⟨m,hm,rfl,left,by rw [hv] at le;simp at le;omega⟩
  obtain ⟨_,_,r,pe⟩ := away hv
  have drop := hm.drop_row (i := e) (r := r) pe.aux pe.row pe.outside
    (fun hp => off hv (List.mem_append_right _ pe.aux) (mem_ports.mp hp).1)
  have cost := drop.price
  have hd := (List.perm_cons_erase pe.row).length_eq
  have ht := (List.perm_cons_erase pe.row).flatten.length_eq
  have := run.wide _ pe.row
  refine ⟨_,drop,rfl,left,?_⟩
  rw [hv] at le
  simp only [Bool.toNat_true] at le
  simp only [m,List.length_cons,List.flatten_cons,List.length_append] at hd ht cost ⊢
  omega

end ExteriorProgram

/-! ## The ten-unit saving excludes the selector on a blocked face -/

theorem Runs.delete_fixed (run : Runs D s n) (ho : ¬Fixed D s)
    (hm : X ⊆ n.X) (nd : X.Nodup) (fix : ∀ i ∈ X, Fixed D (n.port i)) :
    ∃ k, Runs D s k ∧ k.X ⊆ omitNames X n.X ∧ k.v = n.v ∧ k.price + X.length ≤ n.price := by
  obtain ⟨m,hr,basic,sub,eq,le,_⟩ := run.tidy_inputs ho
  let L := X.filter (fun l => l ∈ m.X)
  have old : L ⊆ m.X := by intro i hi;simp [L] at hi;exact hi.2
  have hn : L.Nodup := nd.filter _
  obtain ⟨k,hk,hx,hv,fee⟩ := hr.remove_inputs basic ho old hn (by
    intro l hl
    rw [Net.port,eq]
    exact fix l (List.mem_filter.mp hl).1)
  have keep : k.X ⊆ omitNames X n.X := by
    intro l hl
    obtain ⟨he,off⟩ := mem_omit.mp (hx ▸ hl : l ∈ omitNames L m.X)
    exact mem_omit.mpr ⟨sub he,fun e => off (by simp [L,e,he])⟩
  have := nodup_length_le145 _ _ hk.lin.inputs (fun _ => @keep _)
  have := length_omit_sub hm nd run.lin.inputs
  have len := length_omit_sub old hn hr.lin.inputs
  rw [← hx] at len
  refine ⟨_,hk,keep,hv.trans eq,?_⟩
  unfold Net.price at fee ⊢
  omega

namespace SwitchFormula
variable (h : SwitchFormula σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε M y₀ C y₁ y₂
  α₁ β₁ γ₁ θ ν)
include h

theorem impossible : False := by
  obtain ⟨ρ,hr⟩ := h.full_four.rest h.inst h.big h.balance δ
  have sub (x) (hx : ρ.Dom x) := ((hr.dom _).mp hx).1
  have varies := nonconstant hr.clean (by have := hr.price;have := h.big;omega)
  obtain ⟨select,dom,answer,level,same,ha,hb⟩ := h.representatives hr
  obtain ⟨P,G,bd,ex,short,hA,hB⟩ := h.outer
  have away (hv : θ = true) : e₂ ∉ refs G n.o ∧ q ≠ e₂ ∧ ∃ r, PrivateEnd n e₂ r := by
    have adj := h.last_shift (fun eq => Bool.false_ne_true ((h.straight_w.mpr eq).symm.trans hv))
    exact ⟨fun he => bd.last e₂ h.bK.send adj.1 (ex.exterior _ he),adj.1.symm,adj.2.1⟩
  have use : Same ρ.Dom (fun x => n.v (select x) A.dst) (fun x => θ && n.v x q) := by
    apply ha.trans
    cases θ
    · exact Same.refl _ _
    simp only [Bool.true_and]
    exact h.match_q.symm.restrict sub
  obtain ⟨m',run,inputs,val,fee⟩ := ex.price h.fit.run hA hB short
    (List.mem_append_right _ h.aux) away sub varies select dom answer
    (fun x hx => bd.wire _ _ (dom _ hx) (sub _ hx) (level _ hx) (same _ hx)) use hb
  have nd : [i,j,w].Nodup := by simp [h.sel.qi,h.sel.qj,h.sel.ij]
  have keep : [i,j,w] ⊆ n.X := by simp [h.old h.sel.input,h.old h.sel.left,h.old h.sel.right]
  have fix (l) (hl : l ∈ [i,j,w]) : Fixed ρ.Dom (m'.port l) := by
    rw [val _ (keep hl)]
    apply ((h.reads _ (keep hl)).2.restrict sub).fixed
    refine ⟨xor (σ.sign (a l)) δ,fun x hx => ?_⟩
    obtain ⟨_,hi,hj,hw⟩ := (hr.dom _).mp hx
    have eq : signBit σ x (a l) = δ := by simp at hl;rcases hl with rfl|rfl|rfl <;> assumption
    rw [← eq];simp [signBit,coord,xorDir]
  obtain ⟨r,rr,hx,rv,price⟩ := run.delete_fixed varies (inputs.symm ▸ keep) nd fix
  rw [inputs] at hx
  have fit : Fit ρ r := by
    refine ⟨inst11_of_inst37 hr.clean,rr,?_⟩
    intro l hl
    obtain ⟨old,off⟩ := mem_omit.mp (hx hl)
    have read : Same ρ.Dom (wire r.v l) (coord (a l)) := by
      rw [rv,show wire m'.v l = n.port l from val _ old]
      exact (h.reads _ old).2.restrict sub
    apply atom_iff.mpr
    by_cases nu : a l = u
    · left
      apply read.fixed
      rw [nu]
      refine ⟨xor (σ.sign u) (fourth true δ δ δ),fun x hx => ?_⟩
      obtain ⟨hx',hi,hj,hw⟩ := (hr.dom _).mp hx
      have eq := h.full_four.fourth_eq hx'
      rw [hi,hj,hw] at eq
      rw [← eq];simp [signBit,coord,xorDir]
    have mem : a l ∈ ρ.Re := by
      have inside := hr.perm.mem_iff.mp (h.read_real (List.mem_map_of_mem old))
      have inj := fun {y} (hy : y ∈ k.X) =>
        h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega)) old (h.old hy)
      simp at inside off
      exact inside.resolve_left nu |>.resolve_left (fun e => off.1 (inj h.sel.input e)) |>.resolve_left
        (fun e => off.2.1 (inj h.sel.left e)) |>.resolve_left (fun e => off.2.2 (inj h.sel.right e))
    exact .inr ⟨_,hr.clean.normal.realSub _ mem,read⟩
  have := hr.strict h.below.sharp h.big h.index _ fit
  have := h.price
  have := hr.price
  simp only [List.length_cons,List.length_nil] at price
  omega

end SwitchFormula

theorem FrontStop.la (h : FrontStop σ τ n a q t p b g H m f k) : LA k := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,_,_,_,_,_,hs⟩ := h.switch no
  obtain ⟨_,_,_,_,hl⟩ := hs.lines
  obtain ⟨_,hf⟩ := hl.orient
  obtain ⟨_,_,hc⟩ := hf.core
  obtain ⟨_,_,hm⟩ := hc.main_gate
  obtain ⟨_,_,_,hk⟩ := hm.mixer
  obtain ⟨_,_,_,_,_,bad⟩ := hk.formula
  exact bad.impossible

#print axioms FrontStop.la

end KnuthNet
