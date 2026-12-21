import KnuthConjecture.Network.MeasuredBatch

set_option autoImplicit false

/-! # Pulling colors across the last pivot -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {v : Values} {x y z : Bits} {X Y P : List Nat} {R S : Rows} {r : Row} {q : Nat}
    {D : Domain}

namespace Lin

local notation "trimmed" => S.map (fun r => r.filter (fun i => i != q))

theorem pivot_colors (h : Lin X Y (r::S) P) (hs : Square (Y.erase q) S)
    (hf : Fixed D (wire v q)) (hx : D x) (hy : D y) (hz : D z)
    (ha : DisjointChange v X x y z) (hc : PlainRows v x y z trimmed) :
    PlainRows v x y z S ∧ DisjointChange v Y x y z ∧ DisjointChange v r x y z := by
  have hh := Carried.fix hf hx hy hz ha hc
  have aux : DisjointChange v Y x y z := by
    intro i hi
    by_cases ne : i = q
    · subst i;exact .inl (hf.eq hx hy)
    exact hh.split (hs.det.mem ((List.mem_erase_of_ne ne).mpr hi))
  refine ⟨hh,aux,?_⟩
  intro i hi
  exact (List.mem_append.mp (h.rows _ (List.mem_flatten.mpr ⟨_,List.mem_cons_self,hi⟩))).elim
    (ha i) (aux i)

theorem short_pivot (h : Lin X Y (r::S) P) (hs : Square (Y.erase q) S)
    (hd : r.Nodup) (hv : Fixed D (par v r)) (hf : Fixed D (wire v q))
    (hw : (r.filter (fun i => i != q)).length ≤ 3) : Carried D v X (r::S) trimmed := by
  intro x y z hx hy hz ha he t ht
  obtain ⟨hc,_,hr⟩ := h.pivot_colors hs hf hx hy hz ha he
  rcases List.mem_cons.mp ht with rfl | e
  · exact small_plain hd hv hx hy hz hf hw hr
  exact hc _ e

theorem long_pivot (h : Lin X Y (r::S) P) (hs : Square (Y.erase q) S)
    (hd : r.Nodup) (hv : Fixed D (par v r)) (hf : Fixed D (wire v q))
    (hc : Carried D v X trimmed R) (hm : OneMoving D v (Y.erase q) R) :
    SparseBack D v X (r::S) R := by
  intro x y z hx hy hz ha one two ht t he
  obtain ⟨hs',hy',_⟩ := h.pivot_colors hs hf hx hy hz ha (hc hx hy hz ha ht.plain)
  rcases List.mem_cons.mp he with rfl | e
  · exact large_plain hd hv hx hy hz hf
      (fun _ e => h.rows _ (List.mem_flatten.mpr ⟨_,List.mem_cons_self,e⟩)) hy' one two hm ht
  exact hs' _ e

end Lin

end KnuthNet
