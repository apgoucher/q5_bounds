import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccSemantics

/-! # Reading equality through a single common witness -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_number Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Source.Forcing.Arithmetic.Test (tagged)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapTag mapLit)
open Row.Rejection.Term (tripleMap)
open Least (someIn)
variable {τ T h c l r R Y Z : Fin n}

open MatrixEval (E)
open Index.Emit (Value)
open Q5Bounds.Choice.Relativize (rel)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.shift
  from Q5Bounds.Q5.Lower.RootMatch
variable {η : Nat → Fin n} {ρ : Fin k → E} {μ : Fin k → Fin n}
  {α β : E} {e : Nat}

open private MatrixEval.RejectRoot.Numeric.Emit.ex MatrixEval.RejectRoot.Numeric.Emit.conj
  from Q5Bounds.Q5.Lower.RootMatch
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {w' x' h' o' z' r' u' τ' : Fin n}

private def shared (u v : Fin n) : HF.Formula (n+1) := andF (.eq 0 u.succ) (.eq 0 v.succ)

private theorem common (E : Order.EqEnv Γ) (lu : Pf Γ (.mem u U) 0) :
    Bi Γ (Least.refuteAll U (shared u v)) (HF.Formula.eq u v) K 100 := by
  let P := HF.Formula.eq u v
  let R := shared u v
  let Q := HF.Formula.all ((HF.Formula.mem 0 U.succ).imp (R.imp .bot))
  apply Bi.ofProofs
  · let Δ := (P.imp .bot)::(Q.imp .bot)::Γ
    let l := HF.Formula.mem 0 U.succ
    let Θ := R :: l :: Δ.map (rename Fin.succ)
    have e : Order.EqEnv Θ := (((E.push _).push _).next _).push _
    have h : Pf Θ R 0 := get List.mem_cons_self
    have yx : Pf Θ (.eq 0 u.succ) 24 := h.left (of_decide_eq_true rfl)
    have yz : Pf Θ (.eq 0 v.succ) 24 := h.right (of_decide_eq_true rfl)
    have b := Order.AtRank.trans (by decide) e (Order.AtRank.symm (by decide) e yx) yz
    have no : Pf Θ ((rename Fin.succ P).imp .bot) 0 :=
      get (.tail _ (.tail _ List.mem_cons_self))
    have all : Pf Δ Q 48 :=
      (ap no b).impI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)
    have clash := ap (get (Γ:=Δ) (p:=Q.imp .bot) (d:=0)
      (.tail _ List.mem_cons_self)) all
    exact clash.impI.classical.impI.enlarge (of_decide_eq_true rfl) (by decide)
  · let Δ := Q::P::Γ
    have w := Order.AtRank.refl (k:=K) (by decide) ((E.push P).push Q) u
    have yes : Pf Δ (andF (.eq u u) P) 26 :=
      w.andI (get (d:=0) (.tail _ List.mem_cons_self)) (of_decide_eq_true rfl)
    have t : Pf Δ ((HF.Formula.mem u U).imp ((andF (.eq u u) P).imp .bot)) 2 :=
      ((get (Γ:=Δ) (p:=Q) (d:=0) List.mem_cons_self).allE u).enlarge
        (of_decide_eq_true rfl) le_rfl
    exact (ap (ap t (extra _ (extra _ lu))) yes).impI.impI.enlarge
      (of_decide_eq_true rfl) (by decide)

theorem equalMeaning (B : Tag.Supplied Γ G s Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (lu : Pf Γ (.mem u (s 2)) 0)
    (child : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y σ, Pf Δ (.mem y (f (s 2))) 0 → Pf Δ (ordered y (f τ) σ) 0 →
        Pf Δ (.mem σ (f (s 2))) 0 →
        Meaning Δ (f (s 2)) (f (s 3)) σ (f ∘ η) α (.eq y (f u)) d ∧
        Meaning Δ (f (s 2)) (f (s 3)) σ (f ∘ η) β (.eq y (f v)) d) :
    Meaning Γ (s 2) (s 3) τ η
      (MatrixEval.RejectRoot.Numeric.Emit.ex (MatrixEval.RejectRoot.Numeric.Emit.conj α β))
      (.eq u v) (max d (2^236)+19000) := by
  have both := meaningSome (η:=η) (d:=max (2^233) d + 4000)
    (α:=MatrixEval.RejectRoot.Numeric.Emit.conj α β)
    B live (shared u v) (by
      intro m Δ f e y σ ly ord fresh
      obtain ⟨l,r⟩ := child e y σ ly ord fresh
      rw [shared,Line.rename_and,rename,rename]
      exact (meaningAnd (B.map e) fresh l r).raise (by omega))
  constructor
  intro m Δ f e b val _
  have l := both.read e val (of_decide_eq_true rfl)
  have t := Tag.bridge l (common (v:=f v) (B.basis.map e).eq (carry e lu))
    (by rw [satDepth];decide) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact t.pad (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
