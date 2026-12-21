import KnuthConjecture.Network.QuietErase

set_option autoImplicit false

/-! # Equality on the remaining signs and the two incompatible labellings -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

structure Still (σ ρ : State145) (n : Net) (a : Nat → Nat) (q i j : Nat) (r : Row)
    (p : Nat) (b : Bool) (g T : Box) (w : Bits) (H L : Program) (f : Wiring) (o : Nat)
    (d : Bool) (k : Net) : Prop
    extends QuietCore σ n a q i j r p b g T w H L f o where
  chart : PairRest σ ρ (a i) (a j) b d
  eq : Equality ρ k a
  inputs' : k.X = n.omitPair i j
  value : k.v = n.v
  gates : k.G = rewrite f H
  answer : k.o = o
  both : Runs (Opp σ (a i) (a j) b) (target σ) k
  all_rows : Holds σ.Dom n.v k.R
  rows : ∀ l ∈ k.X, k.R.flatten.count l ≤ n.R.flatten.count l

theorem flat_sublist (h : I.Sublist J) : I.flatten.Sublist J.flatten := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih => rw [List.flatten_cons];exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih => rw [List.flatten_cons,List.flatten_cons];exact ih.append_left _

theorem QuietCore.still (h : QuietCore σ n a q i j r p b g T w H L f o)
    (hj : n.d j = 1) (hr : PairRest σ ρ (a i) (a j) b d) :
    ∃ k, Still σ ρ n a q i j r p b g T w H L f o d k := by
  obtain ⟨m,hm,mx,mv,mg,mo,fee,sub⟩ := h.erase hj
  have fit := h.rest_fit hr ((hm.restrict (fun _ hx => ⟨hr.sub _ hx,hr.side _ hx⟩)).target
    (Same.of_eq fun _ hx => hr.answer _ (hr.sub _ hx) (hr.side _ hx)))
    (fun _ e => (Net.member_pair h.fit.run.lin.inputs).mp (mx ▸ e)) mv
  have price := h.cost hr fit
  have := h.price
  have := hr.price
  have rank : ρ.Fp.length < σ.Fp.length := by have := hr.rank;omega
  have opt := h.lowerIH.same fit (by omega) rank (by omega)
  obtain ⟨k,ko,kb,kp,kx,kv,kg,e,holds,cnt⟩ := opt.tidy_with
    (nonconstant hr.clean (by omega)) (E := σ.Dom) (by
      rw [mv];exact h.fit.run.holds.subset (fun _ hl => sub.subset hl))
  have read : Reads ρ k a := by
    intro l hl
    obtain ⟨hx,ni,nj⟩ := (Net.member_pair h.fit.run.lin.inputs).mp ((kx.trans mx) ▸ hl)
    rw [Net.port,kv,mv]
    exact h.rest_reads hr hx ni nj
  have run : Runs (Opp σ (a i) (a j) b) (target σ) k :=
    ⟨ko.run.lin,(fun _ e => (holds _ e).restrict (fun _ hx => hx.1)),ko.run.wide,ko.run.chain,by rw [kg,kv];exact hm.sound,
      by rw [Net.port,e,kv];exact hm.result⟩
  refine ⟨_,h,hr,⟨hr.clean,by omega,by omega,ko,kb,read,fun _ e hh => h.lowerIH _ e (by omega),
    fun _ e hh => h.rankIH _ e (by omega)⟩,kx.trans mx,kv.trans mv,kg.trans mg,e.trans mo,run,by rwa [kv,mv] at holds,?_⟩
  intro l hl
  rw [cnt l (kx ▸ hl)]
  exact (flat_sublist sub).count_le _

theorem Box.valid.combine {x y : Bits} (h : g.valid x) (h' : g.valid y) :
    g.valid (xorDir x y) :=
  ⟨by simp only [xorDir,h.1,h'.1];exact xor_exchange _ _ _ _,
    fun e => by simp [xorDir,(h.2 e).1,(h.2 e).2,(h'.2 e).1,(h'.2 e).2]⟩


namespace Still
variable (h : Still σ ρ n a q i j r p b g T w H L f o d k)
include h

local notation "D" => Opp σ (a i) (a j) b

theorem unmarked (ha : A ∈ H) (hc : A.conj = true) (hr : A.reads x) : f x ≠ none := by
  intro e
  have hm := h.core.cover _ (hr.refs ha _)
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact Bool.false_ne_true ((h.passes (h.old ha).1 hr).symm.trans hc)
    rcases List.mem_cons.mp hm with rfl | hm
    · exact Bool.false_ne_true ((h.swap.passes (h.old ha).1 hr).symm.trans hc)
    rw [h.identity _ hm] at e
    contradiction
  exact h.survive _ hm e

theorem image (ha : A ∈ H) (hc : A.conj = true) :
    ∃ B ∈ k.G, A.image f = some B := by
  obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp (h.unmarked ha hc (.inl rfl))
  obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp (h.unmarked ha hc (.inr rfl))
  have he : A.image f = some {A with a := x,b := y} := by simp [Box.image,hx,hy]
  exact ⟨_,h.gates.symm ▸ (List.mem_filterMap.mpr ⟨_,ha,he⟩),he⟩

theorem unchanged {v u : Bits} (hv : D v) (hu : D u) (hl : Labels k (xorDir (k.v v) (k.v u)))
    (ha : A ∈ H) (hc : A.conj = true) :
    n.v v A.a = n.v u A.a ∧ n.v v A.b = n.v u A.b := by
  obtain ⟨B,hb,he⟩ := h.image ha hc
  obtain ⟨ea,eb,_,ce⟩ := Box.of_image he
  obtain ⟨za,zb⟩ := (hl.gates _ hb).2 (ce.symm.trans hc)
  rw [h.value] at za zb
  have ed (l t) (hm : l ∈ refs H n.o) (et : f l = some t)
      (hz : xorDir (n.v v) (n.v u) t = false) : n.v v l = n.v u l := by
    have hh := h.faithful _ (h.core.cover _ hm)
    rw [et] at hh
    exact hh.agree hv hu (bxor_false145 hz)
  exact ⟨ed _ _ (box_refs ha _).1 ea za,ed _ _ (box_refs ha _).2 eb zb⟩

theorem impossible : ¬LA k := by
  rintro ⟨δ,hd,inp,out⟩
  obtain ⟨s,hz,flip⟩ := balanced_flip h.fit.inst h.balanced
  let v := ρ.x0
  let u := xorDir v s
  have hv : D v := ⟨h.chart.sub _ (base ρ),h.chart.side _ (base ρ)⟩
  have hu : D u := ⟨dom_translate hv.1 hz,by rw [← hv.2];simp [u,xor11,xorDir,
    flip _ (h.read_real (List.mem_map_of_mem h.left)),flip _ (h.read_real (List.mem_map_of_mem h.right))]⟩
  let z := xorDir (n.v v) (n.v u)
  have in' (l) (e : l ∈ n.X) : z l = true :=
    (h.reads.delta hz hv.1 l e).trans (flip _ (h.read_real (List.mem_map_of_mem e)))
  have input (l) (e : l ∈ k.X) : xor (k.v v l) (k.v u l) = δ l := by
    rw [h.value,inp _ e]
    exact in' _ ((Net.member_pair h.fit.run.lin.inputs).mp (h.inputs' ▸ e)).1
  have labs : Labels k (xorDir (k.v v) (k.v u)) := by
    apply h.both.labels hv hu
    intro A ha hc
    obtain ⟨ea,eb⟩ := (hd.gates A ha).2 hc
    have hh := hd.diff h.both hv hu input
    exact ⟨bxor_false145 ((hh _ (h.both.chain.cover _ (box_refs ha _).1)).trans ea),
      bxor_false145 ((hh _ (h.both.chain.cover _ (box_refs ha _).2)).trans eb)⟩
  have old := h.opt.run.lin.unique (x := w) (y := z)
    (fun l e => (h.partial'.input _ e).trans (in' _ e).symm)
    (fun l e => (h.partial'.rows _ e).trans (h.opt.run.holds.diff hv.1 hu.1 e).symm)
  have zo : z n.o = false := (h.opt.run.result.diff hv.1 hu.1).symm.trans
    ((hd.result h.both hv hu input).trans out)
  have zg : z g.dst = false := by simp [z,xorDir,show n.v v g.dst = n.v u g.dst from h.fixed.eq hv hu]
  have zt : z T.dst = false := by simp [z,xorDir,show n.v v T.dst = n.v u T.dst from h.swap.fixed.eq hv hu]
  apply h.no_core_flip (δ := xorDir w z) (fun l hl => by simp [xorDir,old _ hl])
    (by simp [xorDir,zo,h.partial'.answer]) (by simp [xorDir,zg,h.first]) (by simp [xorDir,zt,h.second])
  intro A ha
  obtain ⟨he,ng,nt⟩ := h.old ha
  exact (h.partial'.valid _ he (not_or.mpr ⟨ng,nt⟩)).combine
    (Box.valid_of_diff (h.opt.run.sound _ he) hv.1 hu.1 (h.unchanged hv hu labs ha))

end Still

#print axioms Still.impossible
end KnuthNet
