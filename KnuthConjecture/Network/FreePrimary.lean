import KnuthConjecture.Network.FreePort
import KnuthConjecture.Network.Labels

set_option autoImplicit false

/-! # Reusing a computation on one representative of each fibre -/

namespace KnuthNet

open KnuthMatrix

variable {n : Net} {D E : Domain} {s t : Sig} {q k : Nat} {v : Values} {V : List Nat}

def Drops (D : Domain) (s : Sig) (n : Net) (q k : Nat) : Prop :=
  ∃ m, Runs D s m ∧ m.X = n.X.erase q ∧
    (∀ i ∈ m.X, ∀ x, D x → m.v x i = n.v x i) ∧ m.gates + k ≤ n.gates

theorem Same.sample {e : Bits → Bits} (h : Same E s t) (he : ∀ x, D x → E (e x)) :
    Same D (s ∘ e) (t ∘ e) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun x hx => hb _ (he x hx)⟩

theorem Runs.sample (h : Runs E t n) (e : Bits → Bits) (he : ∀ x, D x → E (e x))
    (hs : ∀ x, D x → s x = t (e x)) : Runs D s {n with v := n.v ∘ e} := by
  refine ⟨h.lin,?_,h.wide,h.chain,?_,(Same.of_eq (g := t ∘ e) hs).trans (h.result.sample he)⟩
  · intro r hr
    obtain ⟨b,hb⟩ := h.holds _ hr
    exact ⟨b,fun x hx => hb _ (he x hx)⟩
  intro g hg
  have hh := h.sound g hg
  unfold Box.ok Op at *
  split at hh
  · rename_i hc
    obtain ⟨a,b,ha⟩ := hh
    rw [ite_eq_left hc]
    exact ⟨a,b,ha.sample he⟩
  rename_i hc
  rw [ite_eq_right hc]
  exact hh.sample he

theorem Represents.lift (h : Represents D E s v V) (hr : Runs E s n) (hx : n.X = V)
    (hv : n.v = v) :
    ∃ m, Runs D s m ∧ m.X = V ∧ (∀ i ∈ m.X, ∀ x, D x → m.v x i = v x i) ∧ m.gates = n.gates := by
  have ex (x) : ∃ y, D x → E y ∧ s x = s y ∧ ∀ i ∈ V, v x i = v y i := by
    by_cases hd : D x
    · obtain ⟨y,hy⟩ := h _ hd
      exact ⟨y,fun _ => hy⟩
    exact ⟨x,fun h => (hd h).elim⟩
  let e x := Classical.choose (ex x)
  have he (x) (hx : D x) := Classical.choose_spec (ex x) hx
  refine ⟨_,hr.sample e (fun x hx => (he x hx).1) (fun x hx => (he x hx).2.1),hx,?_,rfl⟩
  intro i hi x hm
  change n.v (e x) i = _
  rw [hv]
  exact ((he x hm).2.2 i (hx ▸ hi)).symm

theorem Runs.drop_external (h : Runs D s n) (hl : Live n.G n.o) (ho : ¬Fixed D s)
    (hq : q ∈ n.X) (hu : 1 ≤ n.d q) (hr : q ∉ n.R.flatten)
    (hf : FreeAt D s n.v (n.X.erase q) q)
    (hk : k ≤ 2 ∨ k ≤ 3 ∧ n.d q = 1 ∧ ∀ g ∈ n.G, g.reads q → g.conj = false) :
    Drops D s n q k := by
  let X := n.X.erase q
  let V := X ++ n.Y
  have hp : n.U.Perm (q :: V) := (List.perm_cons_erase hq).append_right n.Y
  have hn := List.nodup_cons.mp (hp.nodup_iff.mp h.lin.names)
  have hv (i) : i ∈ V ↔ i ∈ n.U ∧ i ≠ q := by
    by_cases e : i = q <;> simp [hp.mem_iff,e,hn.1]
  have sub (i) (hi : i ∈ n.R.flatten) :=
    (hv i).mpr ⟨h.lin.rows _ hi,fun e => hr (e ▸ hi)⟩
  have lin : Lin X n.Y n.R [] := ⟨hn.2,sub,by simp,h.lin.square⟩
  have free : FreeAt D (wire n.v n.o) n.v V q := by
    intro x hx
    obtain ⟨y,hy,he,hh,hq⟩ := hf x hx
    refine ⟨y,hy,h.result.symm.agree hx hy he,lin.unique hh ?_,hq⟩
    exact fun r hr => (h.holds _ hr).eq hx hy
  have eq : n.d q = (refs n.G n.o).count q := by
    rw [n.degree (List.mem_append_left _ hq),List.count_eq_zero.mpr hr,Nat.zero_add]
  rw [eq] at hu hk
  obtain ⟨E,H,r,he,rep,hc,hs,hh,hlen⟩ := h.chain.free_port h.sound hl
    (fun e => ho (h.result.fixed e)) (List.mem_append_left _ hq) hv
    free (List.count_pos_iff.mp hu) hk
  let t := {n with X := X,G := H,o := r}
  have run : Runs E s t := ⟨lin.program_ports _ _,h.holds.restrict he,h.wide,hc,hs,
    (h.result.restrict he).trans hh⟩
  have hx : Represents D E s n.v X := by
    intro x hx
    obtain ⟨y,hy,es,hv⟩ := rep x hx
    exact ⟨y,hy,h.result.agree hx (he _ hy) es,fun _ hi => hv _ (List.mem_append_left _ hi)⟩
  obtain ⟨m,hm,hmx,hmv,hg⟩ := hx.lift run rfl rfl
  refine ⟨m,hm,hmx,hmv,?_⟩
  simp only [Net.gates,t] at hg ⊢
  omega

theorem Runs.drop_repeated (h : Runs D s n) (hl : Live n.G n.o) (ho : ¬Fixed D s)
    (hq : q ∈ n.X) (hw : ∀ r ∈ n.R, 2 ≤ (omitNames [q] r).length)
    (hf : FreeAt D s n.v (n.X.erase q) q) : Drops D s n q (n.d q) := by
  let E x := D x ∧ n.v x q = false
  have rep : Represents D E s n.v (n.X.erase q) := hf.select false
  obtain ⟨m,f,ht⟩ := (h.restrict (E := E) (fun _ hx => hx.1)).trace_inputs hl
    (rep.varies ho) (M := [q]) (by simp [hq]) (by simp) (by
      simp only [List.mem_singleton]
      rintro _ rfl
      exact ⟨false,fun _ hx => hx.2⟩) hw
  have hx : m.X = n.X.erase q := by
    rw [ht.inputs]
    rw [h.lin.inputs.erase_eq_filter]
    apply List.filter_congr
    intro i _; by_cases e : i = q <;> simp [e]
  obtain ⟨t,run,hx',hv,hg⟩ := rep.lift ht.run hx ht.val
  refine ⟨t,run,hx',hv,?_⟩
  have hc := ht.price
  simp [Net.price,hx,List.length_erase_of_mem hq] at hc
  have := List.length_pos_of_mem hq
  omega

#print axioms Runs.drop_external
#print axioms Runs.drop_repeated

end KnuthNet
