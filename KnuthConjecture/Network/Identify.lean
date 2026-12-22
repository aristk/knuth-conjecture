import KnuthConjecture.Network.SharedInput

set_option autoImplicit false

/-! # Identifying two primary inputs of a network -/

namespace KnuthNet

open KnuthMatrix

variable {n : Net} {D : Domain} {s : Sig} {q i : Nat} {A : Sig → Prop}

def replaceName (q i t : Nat) := if t = i then q else t

def replaceBox (q i : Nat) (g : Box) : Box :=
  {g with a := replaceName q i g.a, b := replaceName q i g.b}

structure Identified (n k : Net) (q i : Nat) : Prop where
  inputs : k.X = n.X.erase i
  values : k.v = n.v
  aux : k.Y = n.Y
  rows : k.R = n.R.map (List.map (replaceName q i))
  gates : k.G = n.G.map (replaceBox q i)
  output : k.o = replaceName q i n.o
  price : k.price + 1 = n.price

/-- Retaining all rows and gates after renaming an input costs just
    the name. If this is optimal the pair cannot occur together. -/
theorem Runs.identify_full (h : Runs D s n) (hq : q ∈ n.X) (hi : i ∈ n.X)
    (ne : q ≠ i) (hs : Same D (n.port i) (n.port q)) (ho : ¬Fixed D s) :
    ∃ k, Runs D s k ∧ Identified n k q i ∧
      (∀ A, Opt D s A k → ¬Contact n q i) := by
  let v (t : Nat) := if t = i then q else t
  let f (t : Nat) := some (v t)
  let k := n.rebuilt (n.X.erase i) n.Y (n.R.map (List.map v)) f (v n.o)
  have he (t) : Same D (wire n.v t) (wire n.v (v t)) := by
    unfold v
    split
    · rename_i e; subst t; exact hs
    exact Same.refl _ _
  have act : Action f n.G := by
    intro g hg
    have nd : g.dst ≠ i := fun e => h.chain.sep (List.mem_append_left _ hi)
      (mem_ids.mpr ⟨_,hg,e⟩)
    simp [Box.step,f,v,nd]
  have sub : k.U ⊆ n.U := (List.erase_sublist.append_right _).subset
  have arr : Arrives f n.U k.U := by
    intro t ht r hr
    rw [← Option.some.inj hr]
    change v t ∈ n.X.erase i ++ n.Y
    unfold v
    split
    · exact List.mem_append_left _ ((List.mem_erase_of_ne ne).mpr hq)
    rw [List.mem_append,List.mem_erase_of_ne (by assumption : t ≠ i)]
    exact List.mem_append.mp ht
  have hk : Runs D s k := by
    refine ⟨(h.lin.join_inputs hi hq ne.symm).1.program_ports _ _,
      h.holds.rename (fun _ _ => (he _).symm),?_,
      h.chain.rewrite_ok act arr (fun _ ht => h.chain.sep (sub ht)) rfl,
      h.chain.rewrite_sound h.sound (fun t _ => he t),h.result.trans (he _)⟩
    intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    rw [List.length_map]
    exact h.wide _ hr
  have hg (G : Program) : rewrite f G =
      G.map (fun g => {g with a := v g.a, b := v g.b}) := by
    induction G with
    | nil => rfl
    | cons g G ih =>
      rw [rewrite,List.filterMap_cons,List.map_cons]
      change _ :: rewrite f G = _
      rw [ih]
  have size := hk.price
  simp only [k,Net.rebuilt,flat_map_names,hg,List.length_map,List.length_erase_of_mem hi] at size
  refine ⟨k,hk,⟨rfl,rfl,rfl,rfl,hg _,rfl,?_⟩,?_⟩
  · have := List.length_pos_of_mem hi
    have old := h.price
    simp only [k,Net.rebuilt,hg]
    omega
  intro B opt c
  have eq : v q = v i := by simp [v]
  rcases c with ⟨r,hr,_,h1,h2⟩ | ⟨g,hm,h1,h2⟩
  · have nd := opt.distinct_rows ho (r.map v) (List.mem_map_of_mem hr)
    have perm := ((List.perm_cons_erase h1).trans
      ((List.perm_cons_erase ((List.mem_erase_of_ne ne.symm).mpr h2)).cons q)).map v
    have := perm.nodup_iff.mp nd
    simp [eq] at this
  have hm' : {g with a := v g.a, b := v g.b} ∈ k.G := by
    change _ ∈ rewrite f n.G
    rw [hg]
    exact List.mem_map_of_mem hm
  apply opt.different ho _ hm'
  change v g.a = v g.b
  rcases Box.inputs h1 h2 ne with ⟨ea,eb⟩ | ⟨ea,eb⟩ <;> simp [ea,eb,eq]

theorem Runs.identify (h : Runs D s n) (hq : q ∈ n.X) (hi : i ∈ n.X)
    (ne : q ≠ i) (hs : Same D (n.port i) (n.port q)) (ho : ¬Fixed D s) :
    ∃ k, Runs D s k ∧ k.X = n.X.erase i ∧ k.v = n.v ∧ k.price + 1 = n.price ∧
      (∀ A, Opt D s A k → ¬Contact n q i) := by
  obtain ⟨k,run,id,no⟩ := h.identify_full hq hi ne hs ho
  exact ⟨_,run,id.inputs,id.values,id.price,no⟩

#print axioms Runs.identify

end KnuthNet
