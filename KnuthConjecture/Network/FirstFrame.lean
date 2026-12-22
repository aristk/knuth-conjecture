import KnuthConjecture.Network.NestedRoot

set_option autoImplicit false

/-! # Choose the first two variables of the majority restriction -/

namespace KnuthNet.Restriction.Edit

open KnuthMatrix

variable {E : Cost} {a b d t f : Signal} {L : List Signal}

def reindex (m : Trio → Trio) (a : Signal) : Signal := (a.1 ∘ m,a.2 ∘ m)
def reprice (m : Trio → Trio) (E : Cost) : Cost := E.map (· ∘ m)

theorem Tap.reindexing (h : Tap E a b) (m : Trio → Trio) :
    Tap (reprice m E) (reindex m a) (reindex m b) := by
  obtain ⟨u,v,x,y,c⟩ := h
  refine ⟨u,v,?_,?_,c.imp_right ?_⟩
  · simp only [reindex,x]; rfl
  · simp only [reindex,y]; rfl
  rintro ⟨s,hs,e⟩
  exact ⟨_,List.mem_map_of_mem hs,fun i j => e (m i) (m j)⟩

theorem Gate.reindexing (h : Gate E a b d) (m : Trio → Trio) :
    Gate (reprice m E) (reindex m a) (reindex m b) (reindex m d) := by
  obtain ⟨x,y,q,u,v,e,k⟩ := h
  exact ⟨_,_,q,u.reindexing m,v.reindexing m,congrArg (· ∘ m) e,congrArg (· ∘ m) k⟩

theorem From.reindexing (h : From E L d) (m : Trio → Trio) :
    From (reprice m E) (L.map (reindex m)) (reindex m d) := by
  obtain ⟨_,hx,_,hy,g⟩ := h
  exact ⟨_,List.mem_map_of_mem hx,_,List.mem_map_of_mem hy,g.reindexing m⟩

theorem Root.reindexing (h : Root E a b d) (m : Trio → Trio) :
    Root (reprice m E) (reindex m a) (reindex m b) (reindex m d) := by
  obtain ⟨_,g,r⟩ := h
  exact ⟨_,g.reindexing m,r.reindexing m⟩

private theorem substitute (h : From E (t :: basic) b) {x : TB} (m : x ∈ trio)
    (r : Bool → Bool) (eq : ∀ i, t.1 i = r (x i)) :
    ∃ i ∈ trio, ∃ j ∈ trio, ∃ q : Bool → Bool → Bool, ∀ k, b.1 k = q (i k) (j k) := by
  have swap (a : Signal) (u : a ∈ t :: basic) :
      ∃ y ∈ trio, ∃ s : Bool → Bool, ∀ i, a.1 i = s (y i) := by
    rcases List.mem_cons.mp u with rfl|u
    · exact ⟨_,m,r,eq⟩
    exact ⟨_,(basic_in u).1,id,fun _ => rfl⟩
  obtain ⟨a,ma,c,mc,g⟩ := h
  obtain ⟨i,hi,u,hu⟩ := swap _ ma
  obtain ⟨j,hj,v,hv⟩ := swap _ mc
  obtain ⟨q,hq⟩ := g.base
  exact ⟨_,hi,_,hj,fun x y => q (u x) (v y),by intro k;rw [hq,hu,hv]⟩

theorem first_essential (g : From E (t :: basic) b) (h : From E (t :: basic) d)
    (w : Root E b d threshold) {x : TB} (m : x ∈ trio)
    (r : Bool → Bool) (eq : ∀ i, t.1 i = r (x i)) : False := by
  obtain ⟨_,hi,_,hj,q,hq⟩ := substitute g m r eq
  obtain ⟨_,hl,_,hk,p,hp⟩ := substitute h m r eq
  have low := advance (show Lower maj trio 4 from basic_cost) hi hj q hq
  have two := advance low (List.mem_cons_of_mem _ hl) (List.mem_cons_of_mem _ hk) p hp
  exact w.no_short (L := d :: b :: basic) two (by simp) (by simp)

theorem same_first {a : Signal} (ha : a ∈ basic) : a = same a.1 := by
  simp only [basic,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl <;> rfl

theorem framed (h : Parallel E) : ∃ E' : Cost, E'.length = E.length ∧
    ∃ t b d, Gate E' (same X) (same Y) t ∧ From E' (t :: basic) b ∧
      From E' (t :: basic) d ∧ Root E' b d threshold := by
  obtain ⟨t,b,d,⟨a,ma,c,mc,op⟩,g,k,w⟩ := h
  have ha := (basic_in ma).1
  have hc := (basic_in mc).1
  have ne : a.1 ≠ c.1 := by
    intro e
    obtain ⟨q,hq⟩ := op.base
    exact first_essential g k w hc (fun i => q i i) (by intro j;rw [hq,e])
  obtain ⟨z,m,perm,x,y,u,ans⟩ := frame_pair ha hc ne
  have rp : (basic.map (reindex m)).Perm basic := by
    have e := perm.map (fun v => same (v ∘ m))
    simp only [List.map_cons,List.map_nil,x,y,u] at e
    exact e
  have ea : reindex m a = same X := by rw [same_first ma]; exact congrArg same x
  have ec : reindex m c = same Y := by rw [same_first mc]; exact congrArg same y
  have ef : reindex m threshold = threshold := by
    refine Prod.ext ans (funext fun i => ?_)
    have e : trio.any (fun v => v (m i)) = [a.1,c.1,z].any (fun v => v (m i)) := perm.any_eq
    have ev (v w : TB) (h : v ∘ m = w) : v (m i) = w i := congrFun h _
    simp only [trio,List.any_cons,List.any_nil,Bool.or_false,ev _ _ x,ev _ _ y,ev _ _ u] at e
    simpa only [reindex,threshold,disj,Function.comp_apply,Bool.or_assoc] using e
  have first := op.reindexing m
  rw [ea,ec] at first
  have last := w.reindexing m
  rw [ef] at last
  have sub : (t :: basic).map (reindex m) ⊆ reindex m t :: basic :=
    (rp.cons _).subset
  exact ⟨reprice m E,List.length_map _,_,_,_,first,(g.reindexing m).mono (fun _ i => i) sub,
    (k.reindexing m).mono (fun _ i => i) sub,last⟩

end KnuthNet.Restriction.Edit
