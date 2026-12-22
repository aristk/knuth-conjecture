import KnuthConjecture.Network.Expose

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

theorem Box.table {D : Domain} {v : Values} {g : Box} (h : g.ok D v) :
    ∃ f : Bool → Bool → Bool, Same D (wire v g.dst) (fun x => f (v x g.a) (v x g.b)) := by
  unfold Box.ok Op at h
  split at h
  · obtain ⟨a, b, hab⟩ := h
    exact ⟨fun x y => xor a x && xor b y, hab⟩
  exact ⟨xor, h⟩

#print axioms Box.table

theorem Opt.ordinary {D : Domain} {s : Sig} {A : Sig → Prop} {n : Net}
    (ho : Opt D s A n) (hb : Basic n) (hp : NoPair n.R)
    (he : n.surplus ≤ 3) :
    ∃ m : Net, Opt D s A m ∧ Basic m ∧ m.X = n.X ∧ m.Y = [] ∧ m.R = [] ∧ m.price = n.price ∧
      (∀ i ∈ n.X, m.port i = n.port i) ∧ (∀ i ∈ n.X, m.d i = n.d i) := by
  obtain ⟨m, hm, hX, hY, hR, hprice, hv, hd⟩ :=
    ho.run.expose hb.normal hp (by
      have := ho.run.beta hb
      unfold Net.surplus at he
      omega)
  have hop : Opt D s A m := by
    refine ⟨hm, ⟨?_⟩, fun t hr hs => Nat.le_trans (Nat.le_of_eq hprice) (ho.low t hr hs)⟩
    intro i hi
    have hi' : i ∈ n.X := hX ▸ hi
    change ∃ t, A t ∧ Same D (m.port i) t
    rw [hv i hi']
    exact ho.src.input i hi'
  have hn : Normal m.Y m.R m.P := by
    rw [hY, hR]
    exact ⟨by simp, by simp, by simp [Solvent], by simp⟩
  exact ⟨m, hop, ⟨hn, hop.used, hop.live⟩, hX, hY, hR, hprice, hv, hd⟩

#print axioms Opt.ordinary

/-- In a read-once computation two distinct leaves enter a single
    binary function. Once its value is given, neither leaf is needed. -/
theorem Runs.cherry {A : Sig → Prop} {D : Domain} {s : Sig} {n : Net} (h : Runs D s n) (hb : Basic n)
    (hp : NoPair n.R) (ho : Opt D s A n)
    (ht : ¬Fixed D s) (hx : 2 ≤ n.X.length) (hz : n.surplus = 0) :
    ∃ i ∈ n.X, ∃ j ∈ n.X, i ≠ j ∧ ∃ f : Bool → Bool → Bool,
      ∀ x, D x → ∀ y, D y → (∀ k ∈ n.X, k ≠ i → k ≠ j → n.v x k = n.v y k) →
        f (n.v x i) (n.v x j) = f (n.v y i) (n.v y j) → s x = s y := by
  obtain ⟨m, hop, _, hX, hY, hR, hprice, hv, hd⟩ := ho.ordinary hb hp (by omega)
  have hm := hop.run
  have hu : m.U = n.X := by rw [Net.U, hY, List.append_nil, hX]
  obtain ⟨g, G, hg⟩ : ∃ g G, m.G = g :: G := by
    cases he : m.G with
    | nil =>
      have := h.inputs_le hb
      rw [Net.price, Net.price, Net.gates, hR, he, hX] at hprice
      simp only [List.flatten_nil, List.length_nil] at hprice
      omega
    | cons g G => exact ⟨g, G, rfl⟩
  have hne := hop.different ht g (hg.symm ▸ List.mem_cons_self)
  have hc := hm.chain
  have hs := hm.sound
  rw [hg, hu] at hc
  rw [hg] at hs
  have hun (k) (hk : k ∈ n.X) (hh : k = g.a ∨ k = g.b) : k ∉ refs G m.o := by
    have hl := h.input_bound hb hk
    rw [hz, ← hd _ hk, m.degree (hu.symm ▸ hk), hg, refs, List.count_cons, List.count_cons]
      at hl
    intro hr
    have := List.count_pos_iff.mpr hr
    rcases hh with rfl | rfl <;> simp only [beq_self_eq_true, ite_true] at hl <;> omega
  have val (i) (hi : i ∈ n.X) (x) : m.v x i = n.v x i := congrFun (hv _ hi) x
  obtain ⟨f, hf⟩ := Box.table hs.head
  refine ⟨g.a, hc.1, g.b, hc.2.1, hne, f, ?_⟩
  intro x hdx y hdy hrest he
  apply hm.result.agree hdx hdy
  apply hc.2.2.2.on_ports.agree hs.tail hdx hdy
  intro k hk
  obtain ⟨hr, hk'⟩ := mem_ports.mp hk
  rcases List.mem_cons.mp hk' with rfl | hk'
  · apply hf.agree hdx hdy
    rwa [val _ hc.1 x, val _ hc.1 y, val _ hc.2.1 x, val _ hc.2.1 y]
  rw [val k hk' x, val k hk' y]
  exact hrest k hk' (fun e => hun k hk' (.inl e) hr) (fun e => hun k hk' (.inr e) hr)

#print axioms Runs.cherry

end KnuthNet
