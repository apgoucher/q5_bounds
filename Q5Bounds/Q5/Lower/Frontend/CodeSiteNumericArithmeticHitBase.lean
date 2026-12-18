import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateChildHit

/-! # Two term answers in a common finite table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_prod Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {b u v w x y o W : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

theorem withBothTerms (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (left : Pf Γ (CanHit (combined Rest.rest) 0 x w u) e)
    (right : Pf Γ (CanHit (combined Rest.rest) 0 y w v) k)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ W, Pf Δ (finite W) 0 → Pf Δ (accepts (combined Rest.rest) W) 0 →
      Pf Δ (entryF 0 W (f x) (f w) (f u)) 3436 →
      Pf Δ (entryF 0 W (f y) (f w) (f v)) 3436 → Pf Δ .bot d) :
    Pf Γ .bot (e+(k+(max (24+2^225) d+1000)+200)+200) := by
  refine withHit (d:=k+(max (24+2^225) d+1000)+200) (by decide : 0 ≤ 1) left ?_
  intro m Δ f h A fa va l
  have p := carry h right
  rw [canHitMap] at p
  refine withHit (d:=max (24+2^225) d+1000) (by decide : 0 ≤ 1) p ?_
  intro n' Θ g b B fb vb r
  have fA := carry b fa
  have vA := carry b va
  rw [renameFinite] at fA
  rw [renameAccepts] at vA
  have b' := Force.comp h b
  refine withMerge (d:=24) (e:=d) (Q:=.bot) (book.map b')
    reg.union fA fb vA vb (of_decide_eq_true rfl) ?_
  intro z Ξ t₁ t₂ W merge fw ok
  have lt := carry (Force.comp b t₂) l
  have rt := carry t₂ r
  rw [entryMap] at lt rt
  exact go (Force.comp b' t₂) W fw ok (merge.left.liftEntry (by decide : 0 ≤ 1) lt)
    (merge.right.liftEntry (by decide : 0 ≤ 1) rt)

theorem relationMap (kind : Rest.Kind) (g : Fin n → Fin m) :
    rename g (kind.relation b u v o) = kind.relation (g b) (g u) (g v) (g o) := by
  cases kind <;> simp only [Rest.Kind.relation,Line.rename_plus,Line.rename_prod,
    Row.Propositional.law,Line.rename_and,rename]

private theorem secondTermMap (kind : Rest.Kind) (g : Fin n → Fin m) :
    rename g (kind.second W y w b u o) = kind.second (g W) (g y) (g w) (g b) (g u) (g o) := by
  simp only [Rest.Kind.second,Line.rename_ex,Line.rename_and,entryMap,relationMap]
  rfl

theorem twoResult (kind : Rest.Kind) (rel : Pf Γ (kind.relation b u v o) d)
    (left : Pf Γ (entryF 0 W x w u) 3436) (right : Pf Γ (entryF 0 W y w v) 3436) :
    Pf Γ (kind.two W x y w b o) (d+3600) := by
  have h : Fits Γ (kind.second W y w b u o) (d+3500) := by
    unfold Rest.Kind.second
    refine Fits.pad (Fits.some (d:=max 3436 d+24) v ?_) (by omega)
    rw [Line.rename_and,entryMap,relationMap]
    exact (done right).and (done rel)
  apply Fits.pad (d:=max 3436 (d+3500)+24+12) _ (by omega)
    ((kind.twoSize ..).trans (by decide))
  unfold Rest.Kind.two
  apply Fits.some u
  rw [Line.rename_and,entryMap,secondTermMap]
  exact (done left).and h

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
