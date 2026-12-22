import KnuthConjecture.Network.EditLogic

set_option autoImplicit false

/-! # Spending a gate in advance

If an extra input can be computed by a binary operation, making it
available saves at most one gate. Constant and unary operations are
allowed in this auxiliary calculation. -/

namespace KnuthNet.Restriction.Edit

open KnuthMatrix

variable {α : Type} {L : List (Bit α)} {a b d f : Bit α} {n : Nat}
    {D : Domain} {u v w : Sig}

theorem unary_phase (q : Bool → Bool) :
    (∃ x, ∀ b, q b = x) ∨ ∃ x, ∀ b, q b = xor x b := by
  by_cases ne : q false = q true
  · exact .inl ⟨q false,by rintro (_|_);rfl;exact ne.symm⟩
  exact .inr ⟨_,phase ne⟩

/-- Regard each row as a constant or a phase of its argument.
    Two varying rows give a literal or an XOR. One varying row
    gives a corner. -/
theorem binary_shape (q : Bool → Bool → Bool) :
    (∃ r : Bool → Bool, ∀ x y, q x y = r x) ∨ (∃ r : Bool → Bool, ∀ x y, q x y = r y) ∨
    (∃ p, ∀ x y, q x y = xor p (xor x y)) ∨
    ∃ a b p, ∀ x y, q x y = xor p (corner a b x y) := by
  rcases unary_phase (q false) with ⟨a,ha⟩|⟨a,ha⟩ <;>
    rcases unary_phase (q true) with ⟨b,hb⟩|⟨b,hb⟩
  · exact .inl ⟨fun x => if x then b else a,by rintro (_|_) y;exact ha y;exact hb y⟩
  · refine .inr (.inr (.inr ⟨false,xor a b,a,?_⟩))
    rintro (_|_) y
    · simpa [corner] using ha y
    rw [hb]
    simp only [corner,Bool.false_xor,Bool.true_and,← Bool.xor_assoc,
      Bool.xor_self]
  · refine .inr (.inr (.inr ⟨true,xor b a,b,?_⟩))
    rintro (_|_) y
    · rw [ha]
      simp only [corner,Bool.xor_false,Bool.true_and,← Bool.xor_assoc,
        Bool.xor_self,Bool.false_xor]
    simpa [corner] using hb y
  by_cases eq : a = b
  · subst b
    exact .inr (.inl ⟨xor a,by rintro (_|_) y;exact ha y;exact hb y⟩)
  refine .inr (.inr (.inl ⟨a,?_⟩))
  rintro (_|_) y
  · rw [ha,Bool.false_xor]
  rw [hb,← Bool.xor_assoc,Bool.xor_true, Bool.eq_not_of_ne (Ne.symm eq)]

private theorem unary_op (r : Bool → Bool) (e : ∀ x, D x → w x = r (u x)) :
    ∃ k, Op D k u u w := by
  rcases unary_phase r with ⟨b,hb⟩ | ⟨b,hb⟩
  · refine ⟨false,b,fun x hx => ?_⟩
    simp [e x hx,hb]
  refine ⟨true,false,false,b,fun x hx => ?_⟩
  simp [e x hx,hb]

private theorem binary_op (q : Bool → Bool → Bool)
    (e : ∀ t, D t → w t = q (u t) (v t)) :
    (∃ k, Op D k u u w) ∨ (∃ k, Op D k v v w) ∨ ∃ k, Op D k u v w := by
  rcases binary_shape q with ⟨r,h⟩|⟨r,h⟩|⟨p,h⟩|⟨a,b,p,h⟩
  · exact .inl (unary_op r (fun _ hx => (e _ hx).trans (h _ _)))
  · exact .inr (.inl (unary_op r (fun _ hx => (e _ hx).trans (h _ _))))
  · refine .inr (.inr ⟨false,p,fun x hx => ?_⟩)
    simp only [e _ hx,h,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  refine .inr (.inr ⟨true,a,b,p,fun x hx => ?_⟩)
  simp only [e _ hx,h,corner,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem advance (low : Lower f L (n+1)) (ha : a ∈ L) (hb : b ∈ L)
    (q : Bool → Bool → Bool) (eq : ∀ t, d t = q (a t) (b t)) : Lower f (d :: L) n := by
  refine ⟨low.changes,?_⟩
  intro D s v U G o hc hs hr nd m
  obtain ⟨i,hi,e⟩ := List.mem_map.mp (m.perm.mem_iff.mp List.mem_cons_self)
  have he := List.perm_cons_erase hi
  have pm := m.perm.trans (he.map _)
  rw [List.map_cons,e] at pm
  have list := pm.cons_inv
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (list.mem_iff.mp ha)
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (list.mem_iff.mp hb)
  obtain ⟨p,hp⟩ := m.read i hi
  obtain ⟨r,hj'⟩ := m.read j (List.erase_subset hj)
  obtain ⟨t,hk'⟩ := m.read k (List.erase_subset hk)
  let W : Domain := fun x => ∃ y, x = m.row y
  have sub : ∀ x, W x → D x := by rintro _ ⟨x,rfl⟩; exact m.valid x
  have op := binary_op (D := W) (u := wire v j) (v := wire v k) (w := wire v i)
    (fun x y => xor p (q (xor r x) (xor t y))) (by
      rintro _ ⟨x,rfl⟩
      simp only [wire,hp,e,eq,hj',hk',← Bool.xor_assoc,Bool.xor_self,Bool.false_xor])
  obtain ⟨g,hd,ga,gb,ok⟩ : ∃ g : Box, g.dst = i ∧ g.a ∈ U.erase i ∧ g.b ∈ U.erase i ∧
      g.ok W v := by
    rcases op with ⟨c,h⟩|⟨c,h⟩|⟨c,h⟩
    · exact ⟨⟨i,j,j,c⟩,rfl,hj,hj,h⟩
    · exact ⟨⟨i,k,k,c⟩,rfl,hk,hk,h⟩
    exact ⟨⟨i,j,k,c⟩,rfl,hj,hk,h⟩
  have chain : Chain (U.erase i) (g :: G) o := by
    refine ⟨ga,gb,?_,?_⟩
    · rw [hd];exact fun h => (nd.mem_erase_iff.mp h).1 rfl
    rw [hd]
    exact hc.change (fun _ _ h => he.mem_iff.mp h)
      (fun _ h => hc.sep (he.mem_iff.mpr h))
  have snd : Sound W v (g :: G) := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact ok
    exact hs.restrict sub _ hw
  have le := low.cost chain snd (hr.restrict sub) (nd.erase _)
    ⟨m.row,fun x => ⟨x,rfl⟩,m.label,list,fun _ h => m.read _ (List.erase_subset h),m.out⟩
  exact Nat.le_of_succ_le_succ le

theorem finish (enc : α → Bits) (dec : Bits → α) (e : ∀ x, dec (enc x) = x)
    (low : Lower f L 1) (ha : a ∈ L) (u : Bool → Bool) (eq : ∀ t, f t = u (a t)) :
    False := by
  obtain ⟨x,y,ne⟩ := low.changes
  rw [eq,eq] at ne
  have val := phase (transmits ne)
  let U := List.range L.length
  obtain ⟨l,hl⟩ := index_list (U := U) (V := L) List.nodup_range List.length_range
  obtain ⟨i,hi,he⟩ := List.mem_map.mp (show a ∈ U.map l by rw [hl]; exact ha)
  let v : Values := fun t j => l j (dec t)
  let s : Sig := fun t => f (dec t)
  let D : Domain := fun _ => True
  have same : Same D s (wire v i) := by
    refine ⟨u false,fun t _ => ?_⟩
    simp only [s,wire,v,he,eq]
    rw [val (a (dec t)),Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  have m : Model D s v U f L := by
    refine ⟨enc,fun _ => trivial,l,hl ▸ .rfl,?_,false,fun t => ?_⟩
    · exact fun j _ => ⟨false,fun t => by simp [v,e]⟩
    simp [s,e]
  have := low.cost (G := []) hi (by intro g hg;contradiction) same List.nodup_range m
  contradiction

theorem finish3 {f a : Bit Trio} {L : List (Bit Trio)} (low : Lower f L 1)
    (ha : a ∈ L) (u : Bool → Bool) (eq : ∀ t, f t = u (a t)) : False :=
  finish (fun t => fun | 0 => X t | 1 => Y t | _ => Z t) (fun t => (t 0,t 1,t 2))
    (fun _ => rfl) low ha u eq

end KnuthNet.Restriction.Edit
