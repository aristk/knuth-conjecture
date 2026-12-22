import KnuthConjecture.Network.CycleSignals

set_option autoImplicit false

/-! # Removing dead gates and unused ports after a restriction -/

namespace KnuthNet

open KnuthMatrix TableSearch

theorem Chain.trim_live {D : Domain} {s : Sig} {U : List Nat} {G : Program}
    {v : Values} {o : Nat} (hc : Chain U G o)
    (hs : Sound D v G) (hr : Same D s (wire v o)) (ht : ¬Fixed D s)
    : ∃ H r, Chain U H r ∧ Sound D v H ∧ Same D s (wire v r) ∧ Live H r ∧
        (∀ g ∈ H, g.a ≠ g.b) ∧ H.length ≤ G.length := by
  let P (H : Program) := ∃ r, Chain U H r ∧ Sound D v H ∧ Same D s (wire v r)
  have ex : P G := ⟨o,hc,hs,hr⟩
  obtain ⟨H,⟨r,hc',hs',hr'⟩,hm⟩ := minimize P List.length G ex
  have hl : Live H r := by
    apply Classical.byContradiction
    intro he
    obtain ⟨J,hj,he',hc''⟩ := hc'.dead he
    have := hm J ⟨_,hc'',fun _ h => hs' _ (hj.subset h),hr'⟩
    omega
  have hd (g) (hg : g ∈ H) (he : g.a = g.b) : False := by
    obtain ⟨J,u,hj,hs'',hr'',hlt⟩ := hc'.no_duplicate hs'
      (fun hf => ht (hr'.fixed hf)) hg (by rw [he]; exact Same.refl _ _)
    exact Nat.not_lt_of_ge (hm J ⟨_,hj,hs'',hr'.trans hr''⟩) hlt
  exact ⟨_,_,hc',hs',hr',hl,hd,hm G ex⟩

theorem Chain.active_subset {D : Domain} {s : Sig} {U : List Nat} {G : Program}
    {v : Values} {o : Nat} (hc : Chain U G o)
    (hs : Sound D v G) (hr : Same D s (wire v o)) (ht : ¬Fixed D s)
    (hn : U.Nodup) :
    ∃ V H r, Active D s V H v r ∧ V.Sublist U ∧ H.length ≤ G.length := by
  obtain ⟨H,r,hc',hs',hr',hl,hd,le⟩ := hc.trim_live hs hr ht
  let V := U.filter (refs H r).contains
  have act : Active D s V H v r := by
    refine ⟨hc'.narrow List.filter_sublist ?_,hs',hr',hl,
      fun i hi => List.contains_iff_mem.mp (List.mem_filter.mp hi).2,hn.filter _,hd⟩
    exact fun i hi => List.mem_filter.mpr ⟨(mem_ports.mp hi).2,
      List.contains_iff_mem.mpr (mem_ports.mp hi).1⟩
  exact ⟨_,_,_,act,List.filter_sublist,le⟩

end KnuthNet
