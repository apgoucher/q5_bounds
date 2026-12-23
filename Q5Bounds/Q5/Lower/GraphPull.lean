import Q5Bounds.Q5.Lower.GraphRule

/-! # Reflecting an unbounded existential to the graph domain

Send the existential across the graph intact. The strong decoder bounds
its witness there. The second saved continuation opens the result of
that call and applies the return rule to the field it actually received.
All three commands share one finite grid.
-/

namespace Q5Bounds.Q5.Lower

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Within Obj env rename obj)
open MovePullFunding (Base)
open MoveLiveNest (guardAt Strong)
open MoveLive MoveLive.Source
open MoveGraphRadiusKey (key)
open MoveEntryDecoder (VectorAt moved)
open ScopeSupportFibres (Position)

open private LaverWA0.MoveLive.valueHigher from Q5Bounds.Compiler.Operands

variable {F U : Ctx} {Γ : Assumptions F} {c d : Raw F} {rank : Nat}
    {m V : Nat} {s : Base m V} {j : Fin (V+1)} {J G J₀ : Nat}
    {τ υ : Tuple m U} {ρ η : Actual U F} {p w q r D : Position m}

theorem Follows.below (a : Follows (key D J) τ υ) (room : D.val < m) :
    (env tables m U).live υ D := by
  intro i k
  cases i with
  | raw => exact (a.edge k).choose_spec.2.2 room
  | num => exact (show ∀ a : MoveEntryOwner.Value m .num, Within D a by intro a; cases a; trivial) (υ k)
  | cls => exact (a.closed k).elim

/-- Totality extends to the whole parameter list, including at a later
invocation with fresh raw parameters. -/
theorem Installed.parameters (h : Installed tables s j p w q r D J G J₀)
    (small : ∀ i : Variable U .raw, Within r (τ i))
    (closed : ∀ _ : Variable U .cls, False) :
    ∃ υ : Tuple m U, Follows (key D G) τ υ ∧ (env tables m U).live υ D := by
  have ok : Follows (key D G) τ τ := by
    refine ⟨?_,fun _ => rfl,closed⟩
    intro i
    exact ⟨G,rfl,((small i).fix G h.relay.compare.fixes).symm,
      fun _ => LaverWA0.MoveLive.valueHigher (small i) h.window.rd.le⟩
  exact ⟨τ,ok,ok.below (Nat.lt_of_le_of_lt
    (h.live.le.trans ((s.rows 0).trans s.bounded)) s.inside)⟩

def graphContext (j : Fin (V+1)) (rank : Nat) (c d : Raw F) (u : ClearArgs ρ)
    (v : ClearArgs η) : Context (space m F) V where
  permit _ _ := True
  later _ _ _ _ := trivial
  replay _ _ _ _ := trivial
  holds x s := (reflected j c d u v).holds x s ∧
    ∃ (b : VectorAt m V) (a : Nat), Strong tables b rank s a ∧ guardAt V (raw x d) = some (b 0)
  keep := by
    intro x s t fs live h rows
    change Tuple m F at x
    obtain ⟨win,b,a,strong,hit⟩ := h
    refine ⟨(reflected j c d u v).keep live win rows,_,_,strong.keep rows,?_⟩
    rw [raw_move x fs d,MoveLiveNest.guardAt_rename,hit]; rfl

def existence (P : Form (.raw::U)) (ρ : Actual U F) : Form F :=
  inst (P.existsFreeTop Kind.raw) ρ

def graphLaw (c : Raw F) (P : Form (.raw::U)) (ρ : Actual U F) : Form F :=
  (existence P ρ).imp (bounded c (pullNext P ρ))

private def thereCode : Op := .shuffle [0,2] 3 (.declare (.call 0 [1]))

private theorem there (P : Form (.raw::U)) (u : ClearArgs ρ) (v : ClearArgs η)
    (reach : formulaRank (P.existsFreeTop Kind.raw) + 1 < j.val)
    (T : Family (space m F)) :
    Build (fun _ _ => False) (graphContext j rank c d u v)
      (T :: stack m (existence P ρ :: Γ)) (atForm m (existence P η)) 0 thereCode := by
  intro x s E xs keep _ _ holds frame
  change Tuple m F at x
  obtain ⟨⟨_,_,_,_,_,_,_,_,h,_,_,ag⟩,_⟩ := holds
  obtain ⟨k,_,rfl,caller,tail⟩ := frame.uncons
  obtain ⟨_,_,rfl,_,rest⟩ := tail.uncons
  obtain ⟨a,_,rfl,proof,_⟩ := rest.uncons
  let R : Form U := P.existsFreeTop Kind.raw
  refine Checked.shuffle (ys := [k,a]) rfl ?_
  exact h.relay.back.forward R reach ag keep (keep.convert proof (read_inst R ρ u x))
    (keep.convert caller (.kont (read_inst R η v x)))

private theorem middle (P : Form (.raw::U)) (u : ClearArgs ρ) (v : ClearArgs η)
    (hd : valueTerm d = true) (le : formulaRank P ≤ rank)
    (ts : List (Family (space m F))) :
    Build (fun _ _ => False) (graphContext j rank c d u v)
      (atForm m (existence P η) :: ts) (atForm m (bounded d (pullNext P η))) 0 pullCode := by
  intro x s E xs keep live _ holds frame
  change Tuple m F at x
  obtain ⟨⟨_,_,_,_,D,_,_,_,h,_,hit,ag⟩,b,a,strong,guard⟩ := holds
  have same : D = b 0 := Option.some.inj (hit.symm.trans guard)
  have fit : (env tables m U).live (arguments η x) D := ag.below (Nat.lt_of_le_of_lt
    (h.live.le.trans ((s.rows 0).trans s.bounded)) s.inside)
  rw [same] at fit
  obtain ⟨k,_,rfl,caller,tail⟩ := frame.uncons
  obtain ⟨t,_,rfl,proof,_⟩ := tail.uncons
  have input := keep.convert proof (read_inst (P.existsFreeTop Kind.raw) η v x)
  refine Checked.shuffle (ys := [t,k]) rfl ?_
  refine Checked.openWitness (p := P.abstractFreeTop) (β := empty m) (σ := arguments η x) input ?_
  intro H stable prior y b young body
  have actual := stable.convert body (read_abstract tables P (empty m) (arguments η x) y)
  exact pull hd ((arg m d hd).live live) strong guard le stable young v fit
    (stable.convert actual (read_next P η v x y).symm) (prior _ _ _ caller)

private theorem rankEx (P : Form (.raw::U)) :
    formulaRank (P.existsFreeTop Kind.raw) = formulaRank P := by
  simp only [Formula.existsFreeTop,formulaRank,Formula.abstractFreeTop,formulaRank_subst,
    sortRank,Nat.zero_max]

private theorem rankLeft (P : Form (.raw::U)) (ρ : Actual U F) :
    formulaRank (existence P ρ) = formulaRank P := by
  unfold existence inst Formula.substituteFree
  rw [formulaRank_subst,rankEx]

private theorem rankRight (P : Form (.raw::U)) (c : Raw F) (ρ : Actual U F) :
    formulaRank (bounded c (pullNext P ρ)) = formulaRank P := by
  unfold bounded
  rw [rankEx,formulaRank]
  unfold pullNext inst Formula.substituteFree
  rw [formulaRank_subst]
  exact Nat.zero_max _

def graphCode (n : Nat) : Op :=
  lambda n (bindCode (n+2) thereCode
    (bindCode (n+3) pullCode (.shuffle [2,0] 3 reflectCode)))

/-- The row bound is the rank of the predicate. Two cuts and an
implication introduction together save nine grid points. The auxiliary
tuple η and the strong cutoff d do not occur in the conclusion. -/
theorem graphPull (P : Form (.raw::U)) (u : ClearArgs ρ) (v : ClearArgs η)
    (hc : valueTerm c = true) (hd : valueTerm d = true)
    (reach : j.val = rank+2) (le : formulaRank P ≤ rank) :
    Build (fun _ _ => False) (graphContext (m := m) j rank c d u v) (stack m Γ)
      (atForm m (graphLaw c P ρ)) 9 (graphCode (stack m Γ).length) := by
  have wide : formulaRank (graphLaw c P ρ) ≤ V := by
    rw [graphLaw,formulaRank,rankLeft,rankRight]
    omega
  let T := (atForm m (bounded c (pullNext P ρ))).kont
  have low : formulaRank P + 1 < j.val := by omega
  have cost : formulaRank P + 1 ≤ V := by omega
  refine arrowContext (Γ := Γ) (L := 6) wide ?_
  refine bind (S := atForm m (existence P η)) (L := 0) (R := 3)
    (by change formulaRank (existence P η) + 1 ≤ V; rwa [rankLeft])
    (there (Γ := Γ) P u v (by rwa [rankEx]) T) ?_
  refine bind (S := atForm m (bounded d (pullNext P η))) (L := 0) (R := 0)
    (by change formulaRank (bounded d (pullNext P η)) + 1 ≤ V; rwa [rankRight])
    (middle P u v hd le _) ?_
  intro x s E xs keep live paid book frame
  obtain ⟨a,_,rfl,boundedProof,t₁⟩ := frame.uncons
  obtain ⟨_,_,rfl,_,t₂⟩ := t₁.uncons
  obtain ⟨k,vs,rfl,caller,t₃⟩ := t₂.uncons
  refine Checked.shuffle (ys := [k,a]) rfl ?_
  exact reflectBody (Γ := existence P ρ :: Γ) P u v hc hd low x s E (k::a::vs)
    keep live paid book.1 (.cons caller (.cons boundedProof t₃))

end Q5Bounds.Q5.Lower
