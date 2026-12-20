import KnuthConjecture.LowerBound.Chart9
import KnuthConjecture.LowerBound.Save9

set_option autoImplicit false
open ValidateWeightedGENormalization (referencesInput)
namespace C9
open X11
variable {σ τ : State145} {m d e : Nat} {a b c bit : Bool}

def Inputs (σ τ : State145) (H : Wire → Prop) (n : Nat) : Prop :=
  ∃ J : List Nat, J.length + n ≤ reads145 σ ∧
    (∀ i ∈ J, Atom τ (input11 i)) ∧
    ∀ i, referencesInput σ.c i = true → ¬ H (.inp i) →
      Fixed τ (input11 i) ∨ ∃ k ∈ J, Same τ (input11 i) (input11 k)

def Cheap (σ τ : State145) (j : Nat) : Prop :=
  ∃ hj : j < σ.c.length, ∃ i, Fixed τ (input11 i) ∧ Reads σ.c[j] (.inp i)

theorem Fork.spend (f : Fork σ m d e a b c) (h : Min11 σ) (s : Slice σ τ)
    (fix : ∀ v, τ.Dom v → gv11 σ.c d v = bit)
    (G : List Nat) (H : Wire → Prop) {n : Nat} (inp : Inputs σ τ H n)
    (nd : G.Nodup) (bd : ∀ j ∈ G, j ≠ d ∧ j ≠ e ∧ j ≠ m ∧
      (j < m ∨ Cheap σ τ j))
    (hide : ∀ k, H (.gate k) → k < m)
    (he : H (.gate e) ↔ bit = a)
    (safe : ∀ j (hj : j < σ.c.length) w, Reads σ.c[j] w → H w →
      j = d ∨ j = m ∨ (j ∈ G ∧ H (.gate j)) ∨ (j = e ∧ bit = a))
    (skip : ∀ j ∈ G, ¬ H (.gate j) → FreeAt σ τ H j ∨ Cheap σ τ j)
    (cost : phi11 σ - phi11 τ ≤ (if bit = a then 4 else 2 : Int) + G.length + n) : False := by
  obtain ⟨J,len,atoms,inputs⟩ := inp
  have dm := f.dm
  have em := f.em
  have hm := f.hm
  have ne := f.ne
  have gl (j) (mem : j ∈ G) : j < σ.c.length := by
    rcases (bd j mem).2.2.2 with lt|⟨hj,_⟩
    · omega
    · exact hj
  have dn : d ∉ G := fun z => (bd _ z).1 rfl
  have en : e ∉ G := fun z => (bd _ z).2.1 rfl
  have mn : m ∉ G := fun z => (bd _ z).2.2.1 rfl
  have hy (k) (hk : H (.gate k)) := Nat.lt_of_le_of_lt (hide k hk) hm
  have gs (j) (mem : j ∈ G) (nh : ¬ H (.gate j)) : FreeAt σ τ H j := by
    rcases skip j mem nh with free|⟨hj,i,fi,ri⟩
    · exact free
    have ns : ∀ w, Reads σ.c[j] w → ¬ H w := by
      intro w rw hw
      rcases safe j hj w rw hw with eq|eq|inG|⟨eq,_⟩
      · exact (bd _ mem).1 eq
      · exact (bd _ mem).2.2.1 eq
      · exact nh inG.2
      · exact (bd _ mem).2.1 eq
    exact bypass h hj ri ns fi
  by_cases z : bit = a
  · subst bit
    have fm : Fixed τ (gv11 σ.c m) := ⟨c,fun v hv => by simp [f.eval h,fix v hv]⟩
    obtain ⟨r,hr,mr,avoid,free⟩ := mark h s hm fm
    have rn : r ∉ G := by
      intro mem
      rcases (bd _ mem).2.2.2 with lt|⟨_,i,fi,ri⟩
      · omega
      · exact avoid i fi ri
    have rs : ∀ w, Reads σ.c[r] w → ¬ H w := by
      intro w rw hw
      rcases safe r hr w rw hw with eq|eq|mem|⟨eq,_⟩ <;> first | omega | exact rn mem.1
    refine save h s H (r::m::d::e::G) J ?_ ?_ atoms inputs ?_ hy ?_ ?_
    · simp [nd,rn,mn,dn,en,ne]; omega
    · intro j hj
      simp only [List.mem_cons] at hj
      rcases hj with rfl|rfl|rfl|rfl|mem <;> first | omega | exact gl _ mem
    · simp at cost ⊢; omega
    · intro j hj nh
      simp only [List.mem_cons] at hj
      rcases hj with rfl|rfl|rfl|rfl|mem
      · exact free H rs
      · exact .inl fm
      · exact .inl ⟨_,fix⟩
      · exact (nh (he.mpr rfl)).elim
      · exact gs _ mem nh
    · intro j hj nj w rw hw
      apply nj
      rcases safe j hj w rw hw with eq|eq|⟨mem,_⟩|⟨eq,_⟩ <;> simp only [List.mem_cons] <;> grind
  · refine save h s H (m::d::G) J ?_ ?_ atoms inputs ?_ hy ?_ ?_
    · simp [nd,mn,dn]; omega
    · intro j hj
      simp only [List.mem_cons] at hj
      rcases hj with rfl|rfl|mem <;> first | omega | exact gl _ mem
    · simp [z] at cost ⊢; omega
    · intro j hj nh
      simp only [List.mem_cons] at hj
      rcases hj with rfl|rfl|mem
      · refine .inr ⟨.gate e,em,fun t => z (he.mp t),by simp,xor b c,fun v hv => ?_⟩
        have one : xor bit a = true := by
          cases bit <;> cases a <;> first | rfl | exact (z rfl).elim
        rw [f.eval h,fix v hv,one,Bool.true_and,Bool.xor_assoc]; rfl
      · exact .inl ⟨_,fix⟩
      · exact gs _ mem nh
    · intro j hj nj w rw hw
      apply nj
      rcases safe j hj w rw hw with eq|eq|⟨mem,_⟩|⟨_,eq⟩ <;> simp only [List.mem_cons] <;> grind

def Atoms (σ τ : State145) := ∀ i, referencesInput σ.c i = true → Atom τ (input11 i)

theorem subAtoms (h : Min11 σ) (st : Sub σ τ) : Atoms σ τ :=
  fun i ri => st.atoms _ (.inr ⟨i,h.inst.pre.covers i ri,false,by simp⟩)

theorem omitInputs (h : Min11 σ) {H : Wire → Prop} (L : List Nat)
    (nd : L.Nodup) (usedL : ∀ i ∈ L, referencesInput σ.c i = true)
    (atoms : ∀ i, referencesInput σ.c i = true → i ∉ L → Atom τ (input11 i))
    (ok : ∀ i ∈ L, ¬ H (.inp i) → Fixed τ (input11 i) ∨
      ∃ k, referencesInput σ.c k = true ∧ k ∉ L ∧ Same τ (input11 i) (input11 k)) :
    Inputs σ τ H L.length := by
  let J := (used σ).filter fun i => decide (i ∉ L)
  have mem (i) : i ∈ J ↔ referencesInput σ.c i = true ∧ i ∉ L := by
    simp only [J,List.mem_filter,used_iff h,decide_eq_true_eq]
  refine ⟨J,?_,fun i hi => atoms i ((mem i).mp hi).1 ((mem i).mp hi).2,?_⟩
  · rw [← List.length_append]
    apply nodup_length_le145 (J ++ L) (used σ)
    · rw [List.nodup_append]
      exact ⟨(h.inst.pre.Snodup.filter _).filter _,nd,fun i hi b hb eq => ((mem i).mp hi).2 (eq ▸ hb)⟩
    · intro i hi
      apply (used_iff h i).mpr
      exact (List.mem_append.mp hi).elim (fun z => ((mem i).mp z).1) (usedL i)
  · intro i ri nh
    by_cases inL : i ∈ L
    · rcases ok i inL nh with fi|⟨k,rk,nk,same⟩
      · exact .inl fi
      · exact .inr ⟨k,(mem k).mpr ⟨rk,nk⟩,same⟩
    · exact .inr ⟨i,(mem i).mpr ⟨ri,inL⟩,false,by simp⟩

theorem Fork.alias (f : Fork σ m d e a b c) (h : Min11 σ)
    (fix : ∀ v, τ.Dom v → gv11 σ.c d v = bit)
    {w z : Wire} (pd : Pair9 (σ.c[d]'f.dl) w z) :
    Same τ (valW σ w) (valW σ z) := by
  obtain ⟨t,fn⟩ := f.first d f.dl f.dm
  refine ⟨xor bit t,fun v hv => ?_⟩
  rw [← fix v hv,pd.value h.inst.pre.wf fn]
  unfold valW
  simp [Bool.xor_left_comm]

theorem Fork.freePred (f : Fork σ m d e a b c) (h : Min11 σ)
    (fix : ∀ v, τ.Dom v → gv11 σ.c d v = bit)
    {q : Nat} {z : Wire} (pd : Pair9 (σ.c[d]'f.dl) (.gate q) z)
    (lt : wireRefOk q z) {H : Wire → Prop} (nz : ¬ H z) :
    FreeAt σ τ H q :=
  .inr ⟨z,lt,nz,(before h f.dl pd.swap.read).2,f.alias h fix pd⟩

theorem Fork.noE (f : Fork σ m d e a b c) {w} (r : Reads (σ.c[d]'f.dl) w) :
    w ≠ .gate e := by
  intro eq
  subst w
  exact Nat.ne_of_lt f.dm (f.swap.sole f.dl r)

theorem Fork.splitPred (f : Fork σ m d e a b c) (h : Min11 σ) :
    (∃ i j, Pair9 (σ.c[d]'f.dl) (.inp i) (.inp j)) ∨
      ∃ q z, Pair9 (σ.c[d]'f.dl) (.gate q) z ∧ wireRefOk q z := by
  obtain ⟨nc,ne⟩ := h.operands f.dl
  rcases laterPred11 _ _ ne (fun b => (nc b).1) (fun b => (nc b).2) with
    ⟨i,j,l,r⟩|⟨q,z,p,lt⟩
  · exact .inl ⟨i,j,.inl ⟨l,r⟩⟩
  · exact .inr ⟨q,z,p,by cases z <;> first | trivial | exact lt _ rfl⟩

theorem Fork.ref (f : Fork σ m d e a b c) {i}
    (r : Reads (σ.c[d]'f.dl) (.inp i)) : referencesInput σ.c i = true :=
  referencesInput_of_wire _ _ (List.getElem_mem f.dl) i r

theorem Fork.base9 (f : Fork σ m d e a b c) (h : Min11 σ) :
    ∀ {τ : State145} {bit : Bool}, Slice σ τ → Atoms σ τ →
      (∀ v, τ.Dom v → gv11 σ.c d v = bit) →
      (phi11 σ - phi11 τ ≤ (if bit = a then 5 else 3) ∨
        (phi11 σ - phi11 τ ≤ (if bit = a then 6 else 4) ∧
          ∃ i, referencesInput σ.c i = true ∧ Fixed τ (input11 i))) → False := by
  intro τ bit s atoms fix cost
  let H := fun w : Wire => w = .gate e ∧ bit = a
  have hide (k) (hk : H (.gate k)) : k < m := by
    have eq : k = e := Wire.gate.inj hk.1
    exact eq ▸ f.em
  have he : H (.gate e) ↔ bit = a := by simp [H]
  have safe (j) (hj : j < σ.c.length) w (r : Reads σ.c[j] w) (hw : H w) : j = m :=
    f.swap.sole hj (hw.1 ▸ r)
  obtain ⟨L,nd,len,usedL,fl⟩ : ∃ L : List Nat, L.Nodup ∧
      phi11 σ - phi11 τ ≤ (if bit = a then 5 else 3 : Int) + L.length ∧
      (∀ i ∈ L, referencesInput σ.c i = true) ∧ (∀ i ∈ L, Fixed τ (input11 i)) ∧ L.length ≤ 1 := by
    rcases cost with low | ⟨low,i,ri,fi⟩
    · exact ⟨[],by simp,by simpa using low,by simp,by simp,by simp⟩
    · exact ⟨[i],by simp,by by_cases eq : bit = a <;> simp [eq] at low ⊢ <;> omega,by simpa,by simpa,by simp⟩
  rcases f.splitPred h with ⟨i,j,pd⟩|⟨q,z,pd,lt⟩
  · have ij : i ≠ j := fun eq => pd.ne (h.operands f.dl).2 (by rw [eq])
    have go (x y : Nat) (p : Pair9 (σ.c[d]'f.dl) (.inp x) (.inp y)) (nx : x ∉ L) : False := by
      have xy : y ≠ x := fun eq => p.ne (h.operands f.dl).2 (by rw [eq])
      have inp : Inputs σ τ H (x::L).length := by
        apply omitInputs h _ (List.nodup_cons.mpr ⟨nx,nd⟩) _ (fun k r _ => atoms k r)
        · intro k hk _
          rcases List.mem_cons.mp hk with rfl|mem
          · have al : Same τ (input11 k) (input11 y) := f.alias h fix p
            by_cases yl : y ∈ L
            · obtain ⟨t,ht⟩ := fl.1 _ yl
              obtain ⟨u,hu⟩ := al
              exact .inl ⟨xor t u,fun v hv => by rw [hu v hv,ht v hv]⟩
            · exact .inr ⟨y,f.ref p.swap.read,by simp [xy,yl],al⟩
          · exact .inl (fl.1 k mem)
        · intro k hk
          rcases List.mem_cons.mp hk with rfl|mem
          · exact f.ref p.read
          · exact usedL k mem
      exact f.spend h s fix [] H inp (by simp) (by simp) hide he
        (fun j hj w r hw => .inr (.inl (safe j hj w r hw))) (by simp)
        (by by_cases eq : bit = a <;> simp [eq] at len ⊢ <;> omega)
    by_cases im : i ∈ L
    · apply go j i pd.swap
      intro jm
      have := nodup_length_le145 [i,j] L (by simp [ij]) (by simp [im,jm])
      simp at this
      omega
    · exact go i j pd im
  · have qd : q < d := pd.ok h.inst.pre.wf
    have qe : q ≠ e := fun eq => f.noE pd.read (by rw [eq])
    have dm := f.dm
    have inp := omitInputs (τ := τ) (H := H) h L nd usedL (fun i r _ => atoms i r)
      (fun i mem _ => .inl (fl.1 i mem))
    refine f.spend h s fix [q] H inp (by simp) ?_ hide he
      (fun j hj w r hw => .inr (.inl (safe j hj w r hw))) ?_ ?_
    · intro j hj
      rw [List.mem_singleton.mp hj]
      exact ⟨by omega,qe,by omega,.inl (by omega)⟩
    · intro j hj _
      rw [List.mem_singleton.mp hj]
      exact .inl (f.freePred h fix pd lt (fun hz => f.noE pd.swap.read hz.1))
    · by_cases eq : bit = a <;> simp [eq] at len ⊢ <;> omega

end C9
