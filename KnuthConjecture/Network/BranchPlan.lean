import KnuthConjecture.Network.PairPlan

set_option autoImplicit false

/-! # Choose the blocking phase or save an extra unit -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {A X Y P U T Z Q B L W : List Nat} {S : Rows} {v w : Values} {c : Int}

theorem reaches {D : Domain} (h : ¬Fixed D t) (b : Bool) : ∃ x, D x ∧ t x = b := by
  apply Classical.byContradiction
  intro hn
  exact h ⟨!b,fun x hx => Bool.eq_not_of_ne (fun e => hn ⟨x,hx,e⟩)⟩

namespace BranchFace

variable (h : BranchFace σ n a q l g i t p b I J)
include h

theorem atom (hj : j ∈ places n.X I) : j ∈ n.X.erase q := by
  obtain ⟨hm,hx⟩ := places.mem.mp hj
  exact (List.mem_erase_of_ne (show j ≠ q from fun e => h.external (e ▸ h.rows.sub hm))).mpr hx

theorem choose (hd : Discount n.X I k) :
    ∃ τ e, Sub σ τ ∧ Plan σ τ n.v (places n.X I) ((k : Int) + (e : Nat)) ∧
      Assigned τ.Dom n.v (places n.X I) I ∧
      (e = 0 → ∃ x, τ.Dom x ∧ t x = b) := by
  let A := places n.X I
  have ha : Atoms σ n.v A := fun j e =>
    atom_iff.mpr (.inr ⟨_,h.primary (h.atom e),(h.reads _ (h.atom e)).2⟩)
  by_cases hs : k ≤ (if A.Nodup then 0 else 1)
  · obtain ⟨x,hx,hb⟩ := reaches (t := t) (fun e =>
      h.opt.aux_varies h.varies h.basic h.rows.aux (h.cut.value.fixed e)) b
    obtain ⟨τ,e,sub,hp,hf,he⟩ := plan_singles h.grant.inst ha x hx
    refine ⟨_,e,sub,?_,.inl hf,fun z => ⟨_,he z,hb⟩⟩
    intro X Y R P w hl hv hX hw
    obtain ⟨_,_,_,step⟩ := hp hl hv hX hw
    change ∃ T S Q, Step _ _ _ _ _ _ _ T _ S Q ((fees A _ : Int) - _)
    exact ⟨_,_,_,step.mono (by by_cases hn : A.Nodup <;> simp [hn] at hs ⊢ <;> omega)⟩
  rcases hd with hd | ⟨rfl,hd⟩
  · omega
  have nd : A.Nodup := by split at hs <;> first | assumption | omega
  obtain ⟨r,hr,u,ur,ux,z,zr,zx,ne⟩ := hd.resolve_left (fun e => e nd)
  have hu : u ∈ A := places.mem.mpr ⟨List.mem_flatten.mpr ⟨_,hr,ur⟩,ux⟩
  have hz : z ∈ A := places.mem.mpr ⟨List.mem_flatten.mpr ⟨_,hr,zr⟩,zx⟩
  obtain ⟨τ,hv,rate⟩ := h.pair_toll (h.atom hu) (h.atom hz) ne
  obtain ⟨x,hx,hb⟩ := reaches hv b
  have sub : Sub σ τ := rate.elim (fun e => e.1.sub) (fun e => e.1.sub)
  have same : Same τ.Dom (n.port u) (n.port z) :=
    rate.elim And.right (fun e => e.2.1.same e.2.2)
  let L := (A.erase u).erase z
  have al : Atoms τ n.v L := (ha.sub sub).subset fun _ e =>
    List.mem_of_mem_erase (List.mem_of_mem_erase e)
  obtain ⟨ρ,e,sub',pl,hf,he⟩ := plan_singles sub.inst al x hx
  have nl : L.Nodup := (nd.erase _).erase _
  simp only [ite_eq_left nl,Int.zero_add] at pl
  refine ⟨_,e,sub_trans sub sub',?_,.inr ⟨nd,u,hu,z,hz,ne,⟨_,hr,ur,zr⟩,same.restrict sub'.dom,
    fun j hj ju jz => hf _ ((List.mem_erase_of_ne jz).mpr ((List.mem_erase_of_ne ju).mpr hj))⟩,
    fun ze => ⟨_,he ze,hb⟩⟩
  exact plan_pair hu hz ne nd rate pl

theorem plan (hm : Minor n.Y I J U Z) (hi : i ∈ U) :
    ∃ τ c, Sub σ τ ∧ Plan σ τ n.v (places n.X I) c ∧
      Assigned τ.Dom n.v (places n.X I) I ∧ Fixed τ.Dom (n.port i) ∧
      τ.Fp.length < σ.Fp.length ∧
      let f : Int := (places n.X I).length + ((boundary Z I).length : Int) - I.length - c
      f ≤ 0 ∨ (f ≤ 1 ∧ ∀ x, τ.Dom x → (cut11 σ t p b).Dom x) := by
  have lin := ((Simplifies.refl h.opt.run.lin h.opt.run.holds).perm h.rows.perm).lin
  have hc : (places n.X I).length + 2 * I.length + 2 * (boundary Z I).length ≤
      I.flatten.length + 1 := inverse_count lin h.rows.iso hm hi
  have := h.total.1
  obtain ⟨k,hd,le⟩ : ∃ k, Discount n.X I k ∧
      (places n.X I).length + (boundary Z I).length ≤ I.length + k + 1 := by
    by_cases he : I.length < (places n.X I).length
    · exact ⟨1,Discount.one (fun _ e => h.basic.normal.distinct _ (h.rows.row e)) he,by omega⟩
    exact ⟨0,.inl rfl,by omega⟩
  obtain ⟨τ,e,sub,pl,as',ok⟩ := h.choose hd
  have fi := (h.opt.run.lin.isolate h.opt.run.holds h.rows.aux h.rows.perm h.rows.iso)
  have fix : Fixed τ.Dom (n.port i) := (fi.restrict sub.dom).fixed as'.fixed
  refine ⟨_,_,sub,pl,as',fix,?_,?_⟩
  · rcases sub.dim with rfl | lt
    · exact (h.opt.aux_varies h.varies h.basic h.rows.aux fix).elim
    exact lt
  intro f
  by_cases zero : e = 0
  · obtain ⟨x,hx,hb⟩ := ok zero
    refine .inr ⟨by unfold f;omega,?_⟩
    intro y hy
    refine (cut_dom11 h.grant.inst h.cut.linear h.cut.pivot h.cut.odd b y).mpr ⟨sub.dom _ hy,?_⟩
    exact (h.cut.value.symm.agree (sub.dom _ hy) (sub.dom _ hx) (fix.eq hy hx)).trans hb
  exact .inl (by unfold f;omega)

#print axioms plan

end BranchFace
end KnuthNet
