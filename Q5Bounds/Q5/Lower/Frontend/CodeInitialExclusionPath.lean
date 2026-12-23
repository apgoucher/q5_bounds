import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionDense
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionMap

/-! # From paths in the larger order to exclusion

A path producer can refine the condition before fixing a sequence.
After the sequence has been chosen, each of its ground rows may be
established on another dense set.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit.Premise (atIndex)
open Force (Pf Site K pad ap get carry comp)
open HeadForcing.Dependent (History)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

variable {n : Nat} {Γ : List (HF.Formula n)} {p t η C B R X : Fin n}

def AcceptPath (Γ : List (HF.Formula n)) (p t η C B R X : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v u, Pf Δ (.mem v (f C)) 512 → Pf Δ (entry (f B) v (f p)) (2^249) →
      Pf Δ (History ⟨f C,f B,f p⟩ v (f t) (f X) u) (2^249) →
      Dense Δ ⟨f C,f B,f p⟩ v (f η) (f R) (f X) u → Pf Δ .bot (2^250+5)

theorem Reply.accept (r : Reply Γ p t C B R X)
    (A : Foundation.Data Γ ⟨C,B,p⟩) (O : Force.Preorder Γ ⟨C,B,p⟩)
    (E : Order.EqEnv Γ) (ct : Pf Γ (Force.checkAt t η) 120) :
    AcceptPath Γ p t η C B R X := by
  intro m Δ f i v u vv vp hist rows
  exact r i v (pad vv (by decide)) (pad vp (by decide))
    (Dense.solution rows (A.map i) (O.map i) (E.map i) vv
      (pad (Decide.carryCheck i ct) (by decide)) hist)

def Paths (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {f : Fin 7 → Fin n}, Force.extend f Φ Γ →
    Initial.Context Γ (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) →
    Pf Γ (atIndex GraphKit.Orders.both (f 5)) (2^241) →
    ∀ p t η r x C B T C' B' r' x' q,
    LocalFailure Γ (f 1) (f 5) p t η r x C B T →
    Images Γ (f 0) C B r x (f 6) C' B' r' x' →
    SiteAt Γ C B (f 5) → SiteAt Γ C' B' (f 6) →
    Pf Γ (.mem q C) 0 → Pf Γ (entry B q p) (2^239+32) →
    Pieces Γ q C B r x t →
    Foundation.Data Γ ⟨C,B,q⟩ → Foundation.Data Γ ⟨C',B',q⟩ →
    Pf Γ (.mem q C') 0 → AcceptPath Γ q t η C' B' r' x' →
    Pf Γ .bot (2^250+2^248)

theorem Paths.positive {Φ : List (HF.Formula 7)} (a : Paths Φ) :
    Positive (foundationTheory ++ Φ) := by
  intro n Γ f i c o p t η r x C B T C' B' r' x' q z im low high v qp parts reply
  have j : Force.extend f Φ Γ := fun _ h => i _ (List.mem_append_right _ h)
  have k : Force.extend f foundationTheory Γ := fun _ h => i _ (List.mem_append_left _ h)
  have w := applyTwo (P:=.mem 0 1) (by decide) c.part.test
    (conditionFixed c.toCore low v) (pad im.carrier (by decide))
  have e : Pf Γ (.mem q C') (2^248+125) := ap (w.left (of_decide_eq_true rfl)) v
  have u := Force.addContext Γ (.mem q C')
  have yes : AcceptPath Γ q t η C' B' r' x' := reply.accept (foundation k (high.pre q)) (high.pre q) c.upper.eq z.check
  have e₁ := carry u o
  have e₂ := carry u qp
  rw [renameId] at e₁ e₂
  have d := a (comp j u) (c.map u) e₁ p t η r x C B T C' B' r' x' q
    (z.map u) (im.map u) (low.map u) (high.map u) (carry u v) e₂ (parts.map u)
    (foundation (comp k u) ((low.map u).pre q))
    (foundation (comp k u) ((high.map u).pre q)) (get List.mem_cons_self)
    (fun l => yes (comp u l))
  exact (e.cut d).enlarge (of_decide_eq_true rfl) (by decide)

theorem ofPaths {Φ : List (HF.Formula 7)}
    (s : Shared Φ) (cost : ∀ p ∈ Φ, price p ≤ K) (len : Φ.length ≤ 2^236)
    (stable : Stable Φ) (a : Paths Φ) : Exclusion := by
  refine ofPositive (Shared.append foundationPaid s) ?_ ?_
    (by have z : Stable foundationTheory := Stable.closedMap _ id; exact fun {_} f g e => Stable.append z stable f g e) a.positive
  · intro p h
    exact (List.mem_append.mp h).elim (foundationCost p) (cost p)
  · rw [List.length_append,foundationLength]; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
