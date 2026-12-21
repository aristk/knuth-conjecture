import KnuthConjecture.Network.MatchedLift

set_option autoImplicit false

/-! # Contradictions from a matched triple in the two main cases -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

def NoConditional (σ : State145) (n : Net) (a : Nat → Nat) : Prop :=
  ∀ {ρ W u i j q e c g r s K}, Conditional σ ρ n a W u i j q e c g r s K → False

theorem no_conditional (hb : Balanced σ) : NoConditional σ n a :=
  fun h => h.impossible hb

theorem Below.on_optimal (ih : Below RankClaims σ) (hi : Inst37 τ)
    (hp : 10 < phi11 τ) (hd : τ.Fp.length < σ.Fp.length)
    (opt : Opt τ.Dom (target τ) (Input τ) m) (read : Reads τ m d)
    (fee : phi11 τ = (m.price : Int) + 6)
    (good : 16 ≤ phi11 τ ∨ (¬TriangleFree τ ∧ τ.Fp.length = 4 ∧ τ.Re.length = 5 ∧ ¬Relates τ τ.Re)) :
    Aligned τ ∧ Ports τ m d := by
  obtain ⟨k,ho,hb,pr,hx,hv,hg,he,_,deg⟩ :=
    opt.tidy_with (nonconstant hi (by omega)) opt.run.holds
  have ha : Reads τ k d := by
    intro l hl
    rw [Net.port,hv]
    exact read _ (hx ▸ hl)
  have ih' := ih.earlier (τ := τ) hd
  have claims : Aligned τ ∧ Ports τ k d := by
    rw [← pr] at fee
    rcases good with high | ⟨ht,good⟩
    · have eq : Equality τ k d := ⟨hi,high,fee,ho,hb,ha,ih'.lower,ih'.lower.fullRank⟩
      exact ⟨ih.balance _ hi hd k d eq,ih.ports _ hi hd k d eq⟩
    exact (show FaceNet τ k d from ⟨hi,fee,ho,hb,ha,ih',.inr good⟩).classify ht
  refine ⟨claims.1,?_⟩
  have eq (l) (hl : l ∈ k.X) : m.d l = k.d l := by
    have hm : l ∈ m.X := hx ▸ hl
    rw [k.degree (List.mem_append_left _ hl),m.degree (List.mem_append_left _ hm),deg _ hm,hg,he]
  intro l hl hn
  obtain ⟨u,i,j,hr,mem⟩ := claims.2 l hl hn
  exact ⟨_,_,_,⟨hx ▸ hr.left,hx ▸ hr.right,hr.direct,hx ▸ hr.unread,
    (eq i hr.left).trans hr.first,(eq j hr.right).trans hr.second,hg ▸ hr.shared⟩,mem⟩

namespace Shadow
variable (h : Shadow σ τ n a m d f)
include h

theorem conflict (pack : Packed n) (zero : bonus f n.G n.o = 0) (hs : Sub σ τ) (old : τ.Re ⊆ σ.Re)
    (hm : Mounted τ m d u i j) (hu : u ∉ n.X.map a)
    (he : Singles σ τ [u,d i,d j]) (hb : Unblocked σ τ n f [u,d i,d j])
    (hk : IndependentSign σ (ExteriorShift σ τ n f [u,d i,d j]) p)
    (no : NoConditional σ n a ∨ ∃ q ∈ σ.Re, Fixed τ.Dom (coord q) ∧
      Matched σ τ (fun _ => false) q [u,d i,d j]) : False := by
  obtain ⟨x,y,g,e,c,hp⟩ := h.lit hs old hm hu he
    (h.ready_arm hm hb (private_controls zero)) (h.ready_arm hm.swap hb.flip (private_controls zero))
    (h.side hm hk)
  obtain ⟨ρ,W,_,_,_,_,hc,hr⟩ := hp.conditional pack
  rcases no with no | ⟨q,hq,hf,rel⟩
  · exact no hc
  exact hc.impossible (hp.balanced hc.equal hc.perm hr old he hf hq rel)

theorem location (fee : phi11 τ = (m.price : Int) + 6) (hd : τ.Fp.length < σ.Fp.length)
    (good : 16 ≤ phi11 τ ∨ (τ.Fp.length = 4 ∧ τ.Re.length = 5 ∧ ¬Relates τ τ.Re))
    (ht : ¬TriangleFree τ) : Ports τ m d := by
  exact (h.below.on_optimal h.clean h.high hd h.optimal h.reads' fee
    (good.imp_right fun g => ⟨ht,g⟩)).2

theorem matched (fee : phi11 τ = (m.price : Int) + 6) (hd : τ.Fp.length < σ.Fp.length)
    (good : 16 ≤ phi11 τ ∨ (τ.Fp.length = 4 ∧ τ.Re.length = 5 ∧ ¬Relates τ τ.Re))
    (hr : Matched σ τ t q [u,i,j]) :
    ∃ v l r, Mounted τ m d v l r ∧ Matched σ τ t q [v,d l,d r] := by
  obtain ⟨v,l,r,hm,hu⟩ := h.location fee hd good hr.rel.not_free _
    (hr.rel.real _ List.mem_cons_self) hr.rel.not_isolated
  exact ⟨_,_,_,hm,hr.perm (hm.direct.overlap h.clean hr.rel hu List.mem_cons_self)⟩

end Shadow
end KnuthNet
