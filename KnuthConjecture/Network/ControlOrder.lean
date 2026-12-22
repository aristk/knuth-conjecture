import KnuthConjecture.Network.ControlPoint
import KnuthConjecture.Network.GateFacts

set_option autoImplicit false

/-! # Only one moving wire in the prefix can have a cubic term -/

namespace KnuthNet.Restriction.Control

open KnuthMatrix KnuthChart

open Agreement TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o i j : Nat} {g : Box}

open Degree

variable {m : Panel D s v U} {H J : Program} {T : Box} {k : Nat}

theorem initial (ch : Chain U (H ++ J) o) (hi : i ∈ U ++ ids H) : Chain U H i := by
  induction H generalizing U with
  | nil => simpa [ids,Chain] using hi
  | cons g H ih =>
    refine ⟨ch.1,ch.2.1,ch.2.2.1,ih ch.2.2.2 ?_⟩
    exact List.perm_middle.mem_iff.mp hi

theorem incoming (ch : Chain U (H ++ g :: J) o) (r : g.reads i) : i ∈ U ++ ids H := by
  induction H generalizing U with
  | nil => exact List.mem_append_left _ (r.mem ch.1 ch.2.1)
  | cons t H ih => exact List.perm_middle.mem_iff.mpr (ih ch.2.2.2)

def changing (m : Panel D s v U) := moves (corner m false) (corner m true) v

theorem Tight.still (h : Tight m G o i) (hg : g ∈ G) (hc : g.conj = false) :
    changing m g.dst = false := by
  have pair := h.count.2 _ hg hc
  simp only [paired,crossing,Bool.and_eq_true] at pair
  have op := h.sound g hg
  rw [Box.ok,Op,hc,ite_eq_right Bool.false_ne_true] at op
  have e := op.diff (m.valid (edge false)) (m.valid (edge true))
  unfold changing moves corner at *
  simp only [wire] at e
  rw [e,xor_exchange,pair.1.2,pair.2]
  rfl

theorem point_odd (m : Panel D s v U) {b p : Bool}
    (h : ∀ t, v (m.row (false,t)) i = xor p (indicator b t)) :
    face m (wire v i) = true := by
  unfold face
  rw [sample_eval (ρ := m.row ∘ plane) (f := fun x => indicator b (plane x).2)
    (b := p) (fun _ => h _) (by simp)]
  exact singleton b

theorem costly (m : Panel D s v U) (ch : Chain U H i) (snd : Sound D v H)
    (odd : face m (wire v i) = true) : 2 ≤ (H.filter Box.conj).length := by
  apply Nat.le_of_not_gt
  intro sm
  have e := (face_test m).program (face_parity m) ch snd (Same.refl _ _) (by omega)
  exact Bool.false_ne_true (e.symm.trans odd)

theorem Read.before (r : Read m (H ++ g :: J) o i g j) :
    (H.filter Box.conj).length = 2 ∧ ∀ t ∈ J, t.conj = false := by
  obtain ⟨_,b,_,u,_⟩ := r.point
  have le := costly m (initial r.chain (incoming r.chain r.other))
    (fun _ e => r.sound _ (List.mem_append_left _ e)) (point_odd m (b := true) (u false))
  have len := r.count.1
  rw [List.filter_append,List.length_append,and_count_cons,r.read_and r.gate r.port,
    Bool.toNat_true] at len
  refine ⟨by omega,?_⟩
  have : J.filter Box.conj = [] := List.eq_nil_of_length_eq_zero (by omega)
  exact fun _ e => Bool.eq_false_iff.mpr (List.filter_eq_nil_iff.mp this _ e)

/-- With two ANDs there is at most one moving wire of odd weight.
    It has to be the output of the second AND. -/
theorem one_wire (m : Panel D s v U) (ch : Chain U H o) (snd : Sound D v H)
    (still : ∀ t ∈ H, t.conj = false → changing m t.dst = false)
    (len : (H.filter Box.conj).length ≤ 2)
    (hk : k ∈ U ++ ids H) (hj : j ∈ U ++ ids H)
    (mk : changing m k = true) (mj : changing m j = true)
    (ok : face m (wire v k) = true) (oj : face m (wire v j) = true) : k = j := by
  have source (a : Nat) (ha : a ∈ U ++ ids H) (ma : changing m a = true)
      (odd : face m (wire v a) = true) : ∃ t ∈ H, t.dst = a ∧ t.conj = true := by
    rcases List.mem_append.mp ha with hi|hi
    · have he := (face_test m).output (face_parity m) hi (Same.refl _ _) (by decide)
      exact (Bool.false_ne_true (he.symm.trans odd)).elim
    obtain ⟨t,ht,rfl⟩ := mem_ids.mp hi
    refine ⟨t,ht,rfl,?_⟩
    cases e : t.conj
    · exact (Bool.false_ne_true ((still _ ht e).symm.trans ma)).elim
    rfl
  have no (a b : Box) (ca : a.conj = true) (cb : b.conj = true)
      (odd : face m (wire v a.dst) = true) (ord : Before H a b) : False := by
    obtain ⟨L,R,rfl,mem⟩ := ord
    have mem' : b ∈ R.filter Box.conj := List.mem_filter.mpr ⟨mem,cb⟩
    have pos := List.length_pos_of_mem mem'
    have hc : Chain U ((L ++ [a]) ++ R) o := by simpa using ch
    have hh := initial hc (i := a.dst) (by simp [ids])
    have cost := costly m hh (fun _ w => snd _ (by simpa using List.mem_append_left R w)) odd
    rw [List.filter_append,List.length_append,and_count_cons,ca,Bool.toNat_true] at len
    simp [ca] at cost
    omega
  obtain ⟨a,ma,rfl,ca⟩ := source _ hk mk ok
  obtain ⟨b,mb,rfl,cb⟩ := source _ hj mj oj
  by_cases eq : a = b
  · rw [eq]
  exact ((before_or ma mb eq).elim (no a b ca cb ok) (no b a cb ca oj)).elim

#print axioms one_wire

end KnuthNet.Restriction.Control
