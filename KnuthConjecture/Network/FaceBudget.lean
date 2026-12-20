import KnuthConjecture.Network.PairToll

set_option autoImplicit false

/-! # Exact restrictions from index four to index three -/

namespace KnuthNet

open KnuthMatrix KnuthChart

/-- An ordinary program on an affine face before pruning. -/
structure Reduction (τ : State145) (n : Net) (X : List Nat) (H : Program) (r : Nat) (f : Wiring) :
    Prop where
  sub : X ⊆ n.X
  nd : X.Nodup
  size : X.length + 1 = n.X.length
  identity : ∀ i ∈ X, f i = some i
  arrive : Arrives f n.X X
  faithful : Faithful τ.Dom n.v f (n.X ++ ids n.G)
  output : f n.o = some r
  chain : Chain X H r
  sound : Sound τ.Dom n.v H
  route : ∃ P L, Routing f n.G H P L ∧ P.length + L.length + H.length ≤ n.G.length

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {f : Wiring}
  {l : Signal11} {b : Bool} {X M : List Nat} {H J : Program} {r : Nat}

theorem Runs.ordinary_used {D : Domain} {s : Sig} (hr : Runs D s n) (hb : Basic n)
    (hy : n.Y = []) (i) (hi : i ∈ n.X) : i ∈ refs n.G n.o := by
  have he := hr.lin.square.size
  rw [hy,List.length_nil] at he
  have hh : n.R = [] := List.eq_nil_of_length_eq_zero he
  have hu := hb.used i hi
  simpa [Net.L,hh,Net.P,mem_ports,Net.U,hi] using hu

theorem Reduction.fit (hr : Reduction τ n X H r f) (h : Fit σ n)
    (hs : Sub σ τ) (hy : n.Y = []) (hsu : J.Sublist H) (hm : M ⊆ X)
    (hn : M.Nodup) (hc : Chain M J r) : Fit τ ⟨M,[],[],J,r,n.v⟩ := by
  have ht := h.sub hs
  have hf := hr.faithful n.o (by simpa [Net.U,hy] using h.run.chain.answer)
  rw [hr.output] at hf
  refine ⟨ht.inst, ⟨⟨by simpa, by simp, fun _ hi => (mem_ports.mp hi).2, Square.nil⟩,
    by simp [Holds], by simp, ?_, fun _ hg => hr.sound _ (hsu.subset hg),
    ht.run.result.trans hf⟩,fun i hi => ht.atoms _ (hr.sub (hm hi))⟩
  simpa [Net.U] using hc

/-- At most two gates, counting further losses of input names, can
    disappear on a clean face of price four. This also applies if a
    subsequent pruning step is needed to attain that price. -/
theorem Reduction.limit (hr : Reduction τ n X H r f) (h : Equality σ n a)
    (hp : 20 ≤ phi11 σ) (hk : σ.Re.length + 4 = 2 * σ.Fp.length)
    (hy : n.Y = []) (hc : Face σ τ l b) (hd : τ.Fp.length + 1 = σ.Fp.length)
    (hq : phi11 τ = phi11 σ - 4)
    (hsu : J.Sublist H) (hm : M ⊆ X) (hn : M.Nodup) (hj : Chain M J r) :
    n.G.length + X.length ≤ J.length + M.length + 2 := by
  apply Nat.le_of_not_gt
  intro bad
  let m : Net := ⟨M,[],[],J,r,n.v⟩
  have ht : Fit τ m := hr.fit h.fit hc.sub hy hsu hm hn hj
  have hv := h.price
  have hu := h.opt.run.lin.square.size
  rw [hy,List.length_nil] at hu
  have hn' : n.R = [] := List.eq_nil_of_length_eq_zero hu
  have ht' : m.price = J.length + M.length := by simp [m,Net.price,Net.gates]
  have he : n.price = n.G.length + n.X.length := by simp [Net.price,Net.gates,hn']
  have hx := hr.size
  have hlo := h.lowerIH.large ht (by omega) (by omega)
  have heq : phi11 τ = (m.price : Int) + 6 := by omega
  have ho := ht.opt_of_low (nonconstant hc.clean (by omega)) (fun t hf => by
    have := h.lowerIH.large hf (by omega) (by omega)
    omega)
  have hb : Basic m := ⟨⟨by simp [m],by simp [m],by simp [m,Solvent],by simp [m]⟩,ho.used,ho.live⟩
  obtain ⟨d,hread⟩ := ho.src.reads
  have equality : Equality τ m d :=
    ⟨hc.clean,by omega,heq,ho,hb,hread,fun _ hi he => h.lowerIH _ hi (by omega),
      fun _ hi he => h.rankIH _ hi (by omega)⟩
  obtain ⟨P,L,hrt,hlen⟩ := hr.route
  have hused (i) (hi : i ∈ X) := h.opt.run.ordinary_used h.basic hy i (hr.sub hi)
  obtain ⟨R,K,hpay⟩ := hrt.payment hlen hr.output h.basic.live hr.chain hr.nd
    (fun i hi => ⟨i,hused _ hi,hr.identity _ hi⟩) hsu hm hn hj
  let e : Passage σ τ n m := ⟨l,b,hc,a,d,h.opt,hp,h.reads,equality,hy,rfl,rfl,f,X,hr.sub,hm,
    hr.identity,hr.arrive,hr.faithful,hr.output,P,R,K,hpay⟩
  have hk' : τ.Re.length + 3 = 2 * τ.Fp.length := by
    rw [phi11,phi11,h.inst.noAux,hc.clean.noAux] at hq
    omega
  have : 4 + J.length + M.length ≤ n.G.length + X.length := e.three hk'
  omega

#print axioms Reduction.limit

theorem Reduction.tight (hr : Reduction τ n X H r f) (h : Equality σ n a)
    (hp : 20 ≤ phi11 σ) (hk : σ.Re.length + 4 = 2 * σ.Fp.length)
    (hy : n.Y = []) (hc : Face σ τ l b) (hd : τ.Fp.length + 1 = σ.Fp.length)
    (hq : phi11 τ = phi11 σ - 4) :
    n.G.length ≤ H.length + 2 ∧
    (H.length + 2 ≤ n.G.length → Live H r ∧ ∀ i ∈ X, i ∈ refs H r) := by
  have he := hr.limit h hp hk hy hc hd hq (List.Sublist.refl _) (by exact fun _ e => e) hr.nd hr.chain
  refine ⟨by omega, fun hlim => ⟨?_,?_⟩⟩
  · apply Classical.byContradiction
    intro hn
    obtain ⟨J,hs,hl,hj⟩ := hr.chain.dead hn
    have := hr.limit h hp hk hy hc hd hq hs (fun _ e => e) hr.nd hj
    omega
  intro i hi
  apply Classical.byContradiction
  intro hn
  have hch : Chain (X.erase i) H r :=
    hr.chain.change (fun j hj he => (List.mem_erase_of_ne (show j ≠ i from
      fun e => hn (e ▸ hj))).mpr he) (fun _ h => hr.chain.sep (List.mem_of_mem_erase h))
  have := hr.limit h hp hk hy hc hd hq (List.Sublist.refl H)
    (fun _ h => List.mem_of_mem_erase h) (hr.nd.erase i) hch
  rw [List.length_erase_of_mem hi] at this
  have := List.length_pos_of_mem hi
  omega

#print axioms Reduction.tight


end KnuthNet
