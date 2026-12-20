import KnuthConjecture.LowerBound.Nine

namespace C9
open X11
open ValidateWeightedGENormalization (referencesInput)
set_option autoImplicit false
variable {σ τ : State145} {m d e n : Nat} {a b c : Bool}
    {L T E R : List Pin} {x y t : Pin} {z : S}

def Fill (τ : State145) (R : List Pin) (x : Pin) (D : List S) (j : Nat) : Prop :=
  ∀ {G : List S} {k : Nat}, Supply τ G k → (∀ w ∈ R, 0 < w.paths → w.val ∈ G) →
    Supply τ (x.val :: (D ++ G)) (k+j)

def GapAt (σ : State145) (x : Pin) (R : List Pin) (n : Nat) : Prop :=
  ∀ {τ : State145} {D : List S} {j : Nat}, Sub σ τ → Fill τ R x D j →
    Supply τ (D ++ vals (x :: R)) (n-2+j)

def Gap (σ : State145) (T : List Pin) (n : Nat) : Prop :=
  2 ≤ n ∧ ∃ x R, T.Perm (x :: R) ∧ x.paths = 1 ∧ GapAt σ x R n

theorem Gap.perm (h : Gap σ T n) (p : E.Perm T) : Gap σ E n := by
  obtain ⟨hn,x,R,q,hx,o⟩ := h
  exact ⟨hn,x,R,p.trans q,hx,o⟩

theorem GapAt.perm (h : GapAt σ x T n) (p : E.Perm T) : GapAt σ x E n := by
  intro τ D j ht hi
  have c := h (D := D) (j := j) ht (fun h hw => hi h (fun u hu => hw u (p.mem_iff.mp hu)))
  apply c.incl
  simp only [vals,List.map_cons,List.mem_append,List.mem_cons,(p.map Pin.val).mem_iff]
  exact fun _ e => e

theorem active (one : total L = 1) :
    ∃ t R, L.Perm (t :: R) ∧ t.paths = 1 ∧ ∀ u ∈ R, u.paths = 0 := by
  have pos : ∃ t ∈ L, 0 < t.paths := by
    induction L with
    | nil => contradiction
    | cons t L ih =>
      change t.paths + total L = 1 at one
      by_cases h : 0 < t.paths
      · exact ⟨_, .head _, h⟩
      obtain ⟨u,hu,pu⟩ := ih (by omega)
      exact ⟨_,.tail _ hu,pu⟩
  obtain ⟨t,ht,pt⟩ := pos
  obtain ⟨A,B,rfl⟩ := List.append_of_mem ht
  have p : (A ++ t :: B).Perm (t :: (A ++ B)) := List.perm_middle
  unfold total at one
  rw [(p.map _).sum_nat,List.map_cons,List.sum_cons] at one
  refine ⟨_,_,p,by omega,?_⟩
  intro u hu
  obtain ⟨U,V,eq⟩ := List.append_of_mem hu
  rw [eq,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at one
  omega

theorem groupVals (h : Group σ L z true) : ∀ u ∈ vals L, Same σ u z := by
  intro u hu
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
  exact (h t ht).1

theorem chooseOutput (one : total L = 1) (hs : Sum σ x.val y.val z)
    (hg : Group σ L z true) :
    ∃ t R, L.Perm (t :: R) ∧ t.paths = 1 ∧ (∀ u ∈ R, u.paths = 0) ∧
      Sum σ x.val y.val t.val ∧ Group σ (t :: R) t.val true := by
  obtain ⟨t,R,p,pt,zero⟩ := active one
  refine ⟨_,_,p,pt,zero,asOutput hs ?_⟩
  intro u hu
  rw [← p.length_eq]
  exact hg u (p.mem_iff.mpr hu)

theorem startGap (peel : Peel σ false (x :: y :: E) n) (hx : x.single = true)
    (one : total L = 1) (hs : Sum σ x.val y.val z) (hg : Group σ L z true) :
    Gap σ (L ++ E) (n+1) := by
  obtain ⟨t,R,p,pt,zero,_,gt⟩ := chooseOutput one hs hg
  obtain ⟨hn,sup⟩ := peel.drop (A := [x]) (E := y :: E) (by simp [hx])
  change 1 ≤ n at hn
  refine ⟨by omega,t,R ++ E,p.append_right _,pt,?_⟩
  intro τ D j ht hi
  have v := hi (sup.sub ht) (by
    intro w hw pos
    rcases List.mem_append.mp hw with hr | he
    · have := zero w hr; omega
    · exact .tail _ (List.mem_map_of_mem he))
  change Supply τ _ (n-1+j) at v
  apply (v.le (by omega : _ ≤ n+1-2+j)).fan ht (groupVals gt) (.head _)
  simp only [vals,List.map_cons,List.map_append,List.mem_append,List.mem_cons]
  grind

theorem upGap (hn : 2 ≤ n) (ho : GapAt σ x (y :: E) n) (py : y.paths = 1)
    (one : total L = 1) (hs : Sum σ x.val y.val z) (hg : Group σ L z true) :
    Gap σ (L ++ E) (n+1) := by
  obtain ⟨t,R,p,pt,zero,st,gt⟩ := chooseOutput one hs hg
  refine ⟨by omega,t,R ++ E,p.append_right _,pt,?_⟩
  intro τ D j ht hi
  have i : Fill τ (y :: E) x (t.val :: D) (j+1) := by
    intro G k h hw
    have q := hi h (by
      intro w hw' pos
      rcases List.mem_append.mp hw' with hr | he
      · have := zero w hr; omega
      · exact hw _ (.tail _ he) pos)
    rw [← Nat.add_assoc]
    exact q.add (.head _) (.tail _ (List.mem_append_right _ (hw _ (.head _) (by omega))))
      (sumBack (show Sum τ x.val y.val t.val from phaseSub ht st))
  have v := ho ht i
  apply (v.le (by omega : _ ≤ n+1-2+j)).fan ht (groupVals gt) (by simp)
  simp only [vals,List.map_cons,List.map_append,List.cons_append,List.mem_append,List.mem_cons]
  grind

theorem passGap (hn : 2 ≤ n) (ho : GapAt σ t (x :: y :: E) n) (pt : t.paths = 1)
    (px : x.paths = total L) (py : y.paths = total L)
    (hs : Sum σ x.val y.val z) (hg : Group σ L z true) :
    Gap σ (L ++ t :: E) (n+1) := by
  refine ⟨by omega,t,L ++ E,List.perm_middle,pt,?_⟩
  intro τ D j ht hi
  have s : Sum τ x.val y.val z := phaseSub ht hs
  by_cases pos : 0 < total L
  · have i : Fill τ (x :: y :: E) t (D ++ vals L) (j+1) := by
      intro G k h hw
      have u := h.add (hw _ (.head _) (by omega)) (hw _ (.tail _ (.head _)) (by omega)) s
      have b : Supply τ (vals L ++ G) (k+1) := by
        apply u.fan ht (groupVals hg) (.head _)
        simp only [List.mem_append,List.mem_cons]; grind
      have v := hi b (by
        intro w hw' pw
        rcases List.mem_append.mp hw' with hl | he
        · exact List.mem_append_left _ (List.mem_map_of_mem hl)
        · exact List.mem_append_right _ (hw _ (.tail _ (.tail _ he)) pw))
      rw [List.append_assoc]
      exact v.le (by omega)
    apply ((ho ht i).le (by omega : _ ≤ n+1-2+j)).incl
    simp only [vals,List.map_cons,List.map_append,List.mem_append,List.mem_cons]
    grind
  · have i : Fill τ (x :: y :: E) t D j := by
      intro G k h hw
      apply hi h
      intro w hw' pw
      rcases List.mem_append.mp hw' with hl | he
      · obtain ⟨A,B,rfl⟩ := List.append_of_mem hl
        simp only [total,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at pos
        omega
      exact hw _ (.tail _ (.tail _ he)) pw
    have v := (ho ht i).add (by simp [vals] : x.val ∈ _) (by simp [vals] : y.val ∈ _) s
    apply (v.le (by omega : _ ≤ n+1-2+j)).fan ht (groupVals hg) (.head _)
    simp only [vals,List.map_cons,List.map_append,List.mem_append,List.mem_cons]
    grind

theorem Gap.step (h : Gap σ (x :: y :: E) n)
    (px : x.paths = total L) (py : y.paths = total L)
    (hs : Sum σ x.val y.val z) (hg : Group σ L z true) :
    Gap σ (L ++ E) (n+1) := by
  obtain ⟨hn,t,R,p,pt,o⟩ := h
  have ht := p.mem_iff.mpr (.head _)
  rcases List.mem_cons.mp ht with rfl | he
  · exact upGap hn (o.perm p.cons_inv) (by omega) (by omega) hs hg
  rcases List.mem_cons.mp he with rfl | he
  · exact upGap hn (o.perm ((List.Perm.swap _ _ _).trans p).cons_inv) (by omega)
      (by omega) (sumSwap hs) hg
  obtain ⟨A,B,rfl⟩ := List.append_of_mem he
  have pe : (A ++ t :: B).Perm (t :: (A ++ B)) := List.perm_middle
  have q : (x :: y :: (A ++ B)).Perm R := by
    apply List.Perm.cons_inv (a := t)
    exact (List.Perm.swap x t _).trans ((List.Perm.cons x (List.Perm.swap y t _)).trans
      ((pe.symm.cons y |>.cons x).trans p))
  exact (passGap hn (o.perm q) pt px py hs hg).perm (pe.append_left _)

variable {J I : List Nat} {F : List Edge} {g r : Nat}

theorem gapX (h : Min11 σ)
    (hi : ∀ i ∈ I, i ∈ σ.S) (nd : I.Nodup)
    (lin : ∀ j ∈ J, LinGate11 σ.c j ∧ j+1 < σ.c.length)
    (ord : J.Pairwise (· > ·)) (a : Book σ.c J I F)
    (path : ∀ r ∈ J, load σ.c r F = paths11 σ.c r σ.c.length g)
    (mem : r ∈ J) (one : paths11 σ.c r σ.c.length g = 1)
    (sing : ∃ w ∈ preds11 σ.c r, ports145 σ.c w = 1) :
    Gap σ (F.map (tag σ.c)) (I.length + J.length) := by
  induction J generalizing F with
  | nil => contradiction
  | cons j J ih =>
    obtain ⟨lj, hlast⟩ := lin j (by simp)
    have hj : j < σ.c.length := by omega
    obtain ⟨gt, ord'⟩ := List.pairwise_cons.mp ord
    have hw := h.inst.pre.wf
    have before : ∀ r ∈ J, Before σ.c j r := by
      intro r hr
      have := gt r hr
      exact ⟨by omega, fun he => by have := predLower hw he; omega⟩
    obtain ⟨L, E, p, hl, he⟩ := splitEdge F (.gate j)
    obtain ⟨len, pop⟩ := a.pop hw hj before p hl he
    have eq : L.length = ports145 σ.c (.gate j) := by
      simpa [fan, show j ≠ σ.c.length - 1 by omega] using len
    let n := total (L.map (tag σ.c))
    have z : load σ.c j E = 0 := by
      apply loadZero
      intro u hu
      left
      apply waysZero hw
      have hm := a.member (p.mem_iff.mpr (List.mem_append_right L hu))
      have ne := he u hu
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨k, hk, e⟩ := List.mem_map.mp hm
        rw [← e]
        exact gt k ((List.mem_cons.mp hk).resolve_left (fun hkj => ne (by rw [← e, hkj])))
      · obtain ⟨k, _, e⟩ := List.mem_map.mp hm
        rw [← e]
        trivial
    have val : n = paths11 σ.c j σ.c.length g := by
      have t := path j (by simp)
      rw [loadSplit σ.c p hl, paths_self11, z, Nat.one_mul, Nat.add_zero] at t
      exact t
    have lin' := fun r (hr : r ∈ J) => lin r (by simp [hr])
    have path' : ∀ r ∈ J, load σ.c r ((σ.c[j].lhs,n) :: (σ.c[j].rhs,n) :: E) =
        paths11 σ.c r σ.c.length g := by
      intro r hr
      have t := path r (by simp [hr])
      rw [loadSplit σ.c p hl, waysPred hw hj (before r hr).1, Nat.add_mul] at t
      rw [← t, Nat.add_assoc]
      rfl
    have q := p.map (tag σ.c)
    rw [List.map_append] at q
    apply Gap.perm _ q
    have hs := sumTag h hj lj n
    have hg := groupTag (σ := σ) hl eq
    rcases List.mem_cons.mp mem with rfl | mem
    · have peel := (flowX h false (by simp) hi nd lin' ord' (pop n) path').peel
      have one' := val.trans one
      obtain ⟨w,hw,hp⟩ := sing
      simp only [preds11,List.getElem?_eq_getElem hj,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl
      · exact startGap peel (by simp [tag,hp]) one' hs hg
      · exact startGap (peel.reorder (List.Perm.swap _ _ _)) (by simp [tag,hp]) one' (sumSwap hs) hg
    · exact (ih lin' ord' (pop n) path' mem).step rfl rfl hs hg

theorem Fork.before (f : Fork σ m d e a b c) {j : Nat} (jm : j < m) (ne : j ≠ d) :
    Before σ.c d j := by
  have hj := Nat.lt_trans jm f.hm
  refine ⟨ne.symm,fun h => (Nat.ne_of_lt jm) (f.sole hj ?_)⟩
  simpa [preds11,List.getElem?_eq_getElem hj,Reads,eq_comm] using h

theorem Fork.order (f : Fork σ m d e a b c) (h : Min11 σ) :
    ∃ A J : List Nat, (A ++ m :: d :: e :: J).Perm (List.range σ.c.length) ∧
      (A ++ m :: d :: e :: J).Pairwise (Before σ.c) ∧ J.Pairwise (· > ·) ∧
      ∀ j, j ∈ J ↔ j < m ∧ j ≠ d ∧ j ≠ e := by
  let R := (List.range σ.c.length).reverse
  let A := R.filter (fun j => decide (m < j))
  let B := R.filter (fun j => !(decide (m < j)))
  let J := ((B.erase m).erase d).erase e
  have hm := f.hm
  have dm := f.dm
  have em := f.em
  have ne := f.ne
  have mb (j) : j ∈ B ↔ j ≤ m := by simp [B,R]; omega
  have des : R.Pairwise (· > ·) := List.pairwise_reverse.mpr List.pairwise_lt_range
  have ds : B.Pairwise (· > ·) := des.filter _
  have pj : (B.erase m).Perm (d :: (B.erase m).erase d) :=
    List.perm_cons_erase ((List.mem_erase_of_ne (Nat.ne_of_lt dm)).mpr ((mb d).mpr (Nat.le_of_lt dm)))
  have p : B.Perm (m :: d :: e :: J) := by
    refine (List.perm_cons_erase ((mb m).mpr (by omega))).trans (.cons _ (pj.trans ?_))
    apply List.Perm.cons _ (List.perm_cons_erase ?_)
    rw [List.mem_erase_of_ne ne.symm,List.mem_erase_of_ne (Nat.ne_of_lt em),mb]; omega
  have nd : B.Nodup := ds.imp (by intros; omega)
  have dn := p.nodup_iff.mp nd
  simp only [List.nodup_cons,List.mem_cons,not_or] at dn
  have mj (j) : j ∈ J ↔ j < m ∧ j ≠ d ∧ j ≠ e := by
    constructor
    · intro hj
      have := (mb j).mp (p.mem_iff.mpr (by simp [hj]))
      have je : j ≠ e := by rintro rfl; exact dn.2.2.1 hj
      have jd : j ≠ d := by rintro rfl; exact dn.2.1.2 hj
      have jm : j ≠ m := by rintro rfl; exact dn.1.2.2 hj
      omega
    · rintro ⟨lt,jd,je⟩
      simpa [(Nat.ne_of_lt lt),jd,je] using p.mem_iff.mp ((mb j).mpr (Nat.le_of_lt lt))
  have desc : J.Pairwise (· > ·) :=
    ((ds.sublist List.erase_sublist).sublist List.erase_sublist).sublist List.erase_sublist
  have bef (i j : Nat) (lt : i > j) : Before σ.c i j :=
    ⟨by omega,fun he => by have := predLower h.inst.pre.wf he; omega⟩
  refine ⟨A,J,(p.symm.append_left A).trans ((List.filter_append_perm _ R).trans
    (List.reverse_perm _)),?_,desc,mj⟩
  refine List.pairwise_append.mpr ⟨(des.filter _).imp (by intros; apply bef; assumption),?_,?_⟩
  · simp only [List.pairwise_cons]
    refine ⟨?_,?_,?_,desc.imp (by intros; apply bef; assumption)⟩
    · intro j hj
      apply bef
      simp only [List.mem_cons,mj] at hj
      omega
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact f.before f.em f.ne.symm
      exact f.before ((mj j).mp hj).1 ((mj j).mp hj).2.1
    · exact fun j hj => f.swap.before ((mj j).mp hj).1 ((mj j).mp hj).2.2
  · intro i hi j hj
    have := (mb j).mp (p.mem_iff.mpr hj)
    have : m < i := of_decide_eq_true (List.mem_filter.mp hi).2
    exact bef i j (by omega)

theorem Fork.noPath (f : Fork σ m d e a b c) (h : Min11 σ) (j : Nat)
    (jm : j < m) (ne : j ≠ d) : paths11 σ.c d σ.c.length j = 0 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have hj := Nat.lt_trans jm f.hm
    have z (w : Wire) (hw : w ∈ preds11 σ.c j) : ways σ.c d σ.c.length w = 0 := by
      cases w with
      | gate k =>
        have lt := predLower h.inst.pre.wf hw
        exact ih k lt (by omega) (by rintro rfl; exact (f.before jm ne).2 hw)
      | _ => rfl
    rw [waysPred h.inst.pre.wf hj ne,z _ (by simp [preds11,List.getElem?_eq_getElem hj]),
      z _ (by simp [preds11,List.getElem?_eq_getElem hj])]

theorem Gap.close (h : Gap σ (x :: y :: E) n) (ht : Sub σ τ)
    (px : x.paths = 1) (py : y.paths = 1) (zero : ∀ t ∈ E, t.paths = 0)
    (hs : Sum σ x.val y.val z) (hz : Fixed τ z) : Supply τ (vals E) (n-2) := by
  obtain ⟨_,u,R,p,pu,o⟩ := h
  have s : Sum τ x.val y.val z := phaseSub ht hs
  have i : Fill τ R u [] 0 := by
    have hu := p.mem_iff.mpr (.head _)
    rcases List.mem_cons.mp hu with rfl | hu
    · intro G k h hw
      apply insertAlias s hz h
      simpa using hw _ (p.cons_inv.mem_iff.mp (.head _)) (by omega)
    rcases List.mem_cons.mp hu with rfl | hu
    · intro G k h hw
      apply insertAlias (sumSwap s) hz h
      simpa using hw _ (((List.Perm.swap _ _ _).trans p).cons_inv.mem_iff.mp (.head _)) (by omega)
    have := zero u hu; omega
  apply (o ht i).incl
  intro w hw
  change w ∈ vals (u :: R)
  exact (p.map Pin.val).mem_iff.mp (.tail _ (.tail _ hw))

theorem singlePop {G : List Edge} (h : Min11 σ) (hj : d+1 < σ.c.length)
    (ord : ∀ r ∈ J, Before σ.c d r) (hd : ports145 σ.c (.gate d) = 1)
    (p : F.Perm ((.gate d,0) :: (G : List Edge)))
    (book : Book σ.c (d :: J) I F) (n : Nat) :
    Book σ.c J I (((σ.c[d]'(by omega)).lhs,n) :: ((σ.c[d]'(by omega)).rhs,n) :: G) := by
  have dl : d < σ.c.length := by omega
  refine (book.pop h.inst.pre.wf dl ord (L := [(.gate d,0)]) (E := G) p
    (by simp) ?_).2 n
  intro u hu eq
  have cnt := book (.gate d)
  have pos := List.count_pos_iff.mpr
    (show Wire.gate d ∈ G.map Prod.fst from List.mem_map.mpr ⟨u,hu,eq⟩)
  rw [(p.map Prod.fst).count_eq] at cnt
  simp [sources,fan,hd,show d ≠ σ.c.length-1 by omega] at cnt
  omega

def Fork.Bad (f : Fork σ m d e a b c) : Prop :=
  (∃ r, r < d ∧ paths11 σ.c r σ.c.length d = 1 ∧ ∃ w ∈ preds11 σ.c r, ports145 σ.c w = 1) ∨
    (ports145 σ.c (σ.c[d]'f.dl).lhs = 1 ∧ ports145 σ.c (σ.c[d]'f.dl).rhs = 1)

theorem Fork.strip (f : Fork σ m d e a b c) (h : Min11 σ) (bad : f.Bad)
    (ht : Sub σ τ) (hz : Fixed τ (gv11 σ.c d)) :
    ∃ (x y : S) (E B : List S) (A : List Nat) (k n : Nat),
      Sum σ x y (gv11 σ.c e) ∧ Supply τ (x :: y :: E) n ∧
      Tail σ (circuitOutput σ.c) B k A ∧
      B.Perm (List.replicate (ports145 σ.c (.gate m)) (gv11 σ.c m) ++ E) ∧
      n + 5 + k ≤ vWeight37 σ := by
  have hw := h.inst.pre.wf
  have hm := f.hm
  have dm := f.dm
  have em := f.em
  have dl := f.dl
  have el := f.swap.dl
  have next := f.next h
  obtain ⟨A,J,p,ord,desc,mj⟩ := f.order h
  have ha : ∀ j ∈ A, j < σ.c.length := fun j hj =>
    List.mem_range.mp (p.mem_iff.mp (List.mem_append_left _ hj))
  have init := fullBook h (by omega) p
  have ne : σ.c ≠ [] := fun e => by simp [e] at hm
  obtain ⟨B, book, zero, tail⟩ := tailX h A 0 ha ord init
    (by simp) (.done ⟨false, fun v _ => by
      rw [Bool.xor_false]
      exact circuitOutput_eq_getD_last σ.c ne v⟩)
  rw [Nat.zero_add] at tail
  obtain ⟨L, E, perm, hl, he⟩ := splitEdge B (.gate m)
  obtain ⟨bm,ord'⟩ := List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1
  obtain ⟨bd,ord''⟩ := List.pairwise_cons.mp ord'
  have be := (List.pairwise_cons.mp ord'').1
  obtain ⟨len, pop⟩ := book.pop hw hm bm perm hl he
  have len' : L.length = ports145 σ.c (.gate m) := by
    simpa [fan, show m ≠ σ.c.length - 1 by omega] using len
  have pd : ((σ.c[m].lhs,0) :: (σ.c[m].rhs,0) :: E).Perm ((.gate d,0) :: (.gate e,0) :: E) := by
    rcases f.pair with ⟨l,r⟩ | ⟨l,r⟩
    · rw [l,r]
    · rw [l,r]; exact .swap _ _ _
  have bookD := singlePop h (by omega) bd f.pd pd (pop 0) 1
  let D : List Edge := [(σ.c[d].lhs,1),(σ.c[d].rhs,1)]
  let H : List Edge := [(σ.c[e].lhs,0),(σ.c[e].rhs,0)]
  have pe : (D ++ (.gate e,0) :: E).Perm ((.gate e,0) :: (D ++ E)) := List.perm_middle
  have bookE := singlePop h (by omega) be f.pe pe bookD 0
  have pref : Book σ.c J (σ.S.filter (referencesInput σ.c)) (D ++ (H ++ E)) := by
    have q : (H ++ (D ++ E)).Perm (D ++ (H ++ E)) := by
      rw [← List.append_assoc,← List.append_assoc]; exact List.perm_append_comm.append_right _
    intro w
    rw [← (q.map _).count_eq]; exact bookE w
  have hzero : ∀ u ∈ H ++ E, u.2 = 0 := by
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · simp [H] at hu; rcases hu with rfl | rfl <;> rfl
    exact zero u (perm.mem_iff.mpr (List.mem_append_right _ hu))
  have path : ∀ r ∈ J, load σ.c r (D ++ (H ++ E)) = paths11 σ.c r σ.c.length d := by
    intro r hr
    rw [waysPred hw dl ((mj r).mp hr).2.1.symm]
    change ways σ.c r σ.c.length σ.c[d].lhs * 1 +
      (ways σ.c r σ.c.length σ.c[d].rhs * 1 + load σ.c r (H ++ E)) = _
    rw [loadZero (fun u hu => Or.inr (hzero u hu)), Nat.add_zero, Nat.mul_one, Nat.mul_one]
  have lin : ∀ j ∈ J, LinGate11 σ.c j ∧ j+1 < σ.c.length := by
    intro j hj
    have lt := ((mj j).mp hj).1
    exact ⟨linGate_of_prefix11 hw m f.first j lt (by omega),by omega⟩
  let I := σ.S.filter (referencesInput σ.c)
  have hi : ∀ i ∈ I, i ∈ σ.S := fun _ h => (List.mem_filter.mp h).1
  have nd : I.Nodup := h.inst.pre.Snodup.filter _
  let T := (H ++ E).map (tag σ.c)
  let x := tag σ.c (σ.c[d].lhs,1)
  let y := tag σ.c (σ.c[d].rhs,1)
  have core : 2 ≤ I.length + J.length ∧ Supply τ (vals T) (I.length + J.length - 2) := by
    rcases bad with ⟨r,lt,one,sing⟩ | ⟨pl,pr⟩
    · have re : r ≠ e := by
        rintro rfl
        have := f.swap.noPath h d dm f.ne
        omega
      have mem := (mj r).mpr ⟨by omega,by omega,re⟩
      have gap : Gap σ (x :: y :: T) (I.length + J.length) :=
        gapX h hi nd lin desc pref path mem one sing
      refine ⟨gap.1,gap.close ht rfl rfl ?_ (sumTag h dl (f.lin h) 1) hz⟩
      intro t ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      exact hzero u hu
    · have peel : Peel σ false (x :: y :: T) (I.length + J.length) :=
        (flowX h false (by simp) hi nd lin desc pref path).peel
      obtain ⟨le,s⟩ := peel.drop (A := [x,y]) (E := T) (by simp [x,y,tag,pl,pr])
      exact ⟨le,s.sub ht⟩
  refine ⟨_,_,E.map (value σ.c),_,_,_,I.length + J.length - 2,sumTag h el (f.swap.lin h) 0,?_,tail,?_,?_⟩
  · have s := core.2
    rw [show vals T = (H ++ E).map (value σ.c) by unfold T vals; rw [List.map_map]; rfl] at s
    exact s
  · have eq : L.map (value σ.c) = List.replicate (ports145 σ.c (.gate m)) (gv11 σ.c m) := by
      rw [← len']
      apply List.ext_getElem (by simp)
      intro i hi hj
      rw [List.getElem_map,List.getElem_replicate,value,hl _ (List.getElem_mem _)]
      rfl
    rw [← eq,← List.map_append]
    exact perm.map _
  · have size := p.length_eq
    rw [List.length_append,List.length_cons,List.length_cons,List.length_cons,List.length_range] at size
    have := core.1
    unfold vWeight37 reads145
    unfold I at *
    omega

theorem Fork.noReversal9 (f : Fork σ m d e a b c) (h : Min11 σ)
    (bad : (∃ r, r < d ∧ paths11 σ.c r σ.c.length d = 1 ∧ ∃ w ∈ preds11 σ.c r,
      ports145 σ.c w = 1) ∨ (ports145 σ.c (σ.c[d]'f.dl).lhs = 1 ∧
        ports145 σ.c (σ.c[d]'f.dl).rhs = 1)) : False := by
  obtain ⟨p,hp,ho⟩ := h.lin_pivot11 f.dl (f.lin h)
  let l := lsig11 σ.c d
  let block := xor a (gv11 σ.c d (fun _ => false))
  obtain ⟨u,cheap⟩ : ∃ u, (u = block ∧ cost11 σ l p u ≤ 6) ∨ cost11 σ l p u ≤ 4 := by
    by_cases q : cost11 σ l p block ≤ 6
    · exact ⟨_,.inl ⟨rfl,q⟩⟩
    have := cost_avg11 h.inst l hp block
    have := cost_even11 σ l p block
    exact ⟨!block,.inr (by omega)⟩
  let τ := cut11 σ l p u
  have lin := linGate_boolLinear11 h.inst.pre.wf (f.lin h)
  have ht : Sub σ τ := netCutSub h.inst lin hp ho u
  have hd : τ.Fp.length < σ.Fp.length := by
    have := cut_dim11 l hp u; unfold τ; omega
  have fix (v) (hv : τ.Dom v) : gv11 σ.c d v = xor u (gv11 σ.c d (fun _ => false)) :=
    gv_cut11 _ _ ((cut_dom11 h.inst lin hp ho u v).mp hv).2
  obtain ⟨x,y,E,B,A,k,n,s,sup,tail,perm,sz⟩ := f.strip h bad ht ⟨_,fix⟩
  have pay {j} (v : Supply τ B j)
      (cost : (j : Int) + k + mass τ B + cost11 σ l p u ≤ (vWeight37 σ : Int) + B.length) :
      False := by
    obtain ⟨i,le,net⟩ := v
    exact compileX h ht hd net tail 0 (by omega) (by simp) (by
      change (i : Int) + k + mass τ B + cost11 σ l p u ≤ _
      omega)
  have useB (v) (hv : v ∈ B) : v = gv11 σ.c m ∨ v ∈ E := by
    rcases List.mem_append.mp (perm.mem_iff.mp hv) with hm | he
    · exact .inl (List.mem_replicate.mp hm).2
    exact .inr he
  by_cases bl : xor u (gv11 σ.c d (fun _ => false)) = a
  · have hm : Fixed τ (gv11 σ.c m) := ⟨c,fun v hv => by rw [f.eval h,fix v hv,bl]; simp⟩
    have sb : Supply τ B n := by
      apply sup.copy
      intro v hv
      rcases useB v hv with rfl | he
      · exact .inl hm
      exact .inr ⟨_,.tail _ (.tail _ he),phaseId _ _⟩
    apply pay sb
    have live := h.live m (f.next h)
    have z := massZero (τ := τ) (U := List.replicate (ports145 σ.c (.gate m)) (gv11 σ.c m))
      (fun v hv => (List.mem_replicate.mp hv).2.symm ▸ hm)
    have hmass := (massRP ht E).2
    have len := perm.length_eq
    rw [List.length_append,List.length_replicate] at len
    unfold mass at z hmass ⊢
    rw [(perm.map _).sum_nat,List.map_append,List.sum_append,z]
    omega
  · have nc : u ≠ block := by
      intro eq; apply bl; rw [eq]; simp [block]
    have same : Same τ (gv11 σ.c m) (gv11 σ.c e) := by
      refine ⟨xor b c,fun v hv => ?_⟩
      have on : xor (xor u (gv11 σ.c d (fun _ => false))) a = true := by
        generalize xor u (gv11 σ.c d (fun _ => false)) = t at *
        cases t <;> cases a <;> simp_all
      rw [f.eval h,fix v hv,on,Bool.true_and,Bool.xor_assoc]
    have more := sup.add (.head _) (.tail _ (.head _)) (show Sum τ x y (gv11 σ.c e) from phaseSub ht s)
    have sb : Supply τ B (n+1) := by
      apply more.copy
      intro v hv
      rcases useB v hv with rfl | he
      · exact .inr ⟨_,.head _,same⟩
      exact .inr ⟨_,.tail _ (.tail _ (.tail _ he)),phaseId _ _⟩
    apply pay sb
    have := (massRP ht B).2
    have bound := cheap.resolve_left (fun hp => nc hp.1)
    omega

end C9
