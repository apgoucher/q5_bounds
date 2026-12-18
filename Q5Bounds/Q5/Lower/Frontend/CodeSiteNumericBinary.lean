import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinaryTable

/-! # Binary gates reuse the two child tables by finite union -/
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
open private Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

private theorem withBoth (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (left : Pf Γ (CanHit (combined Rest.rest) 1 x w u) e)
    (right : Pf Γ (CanHit (combined Rest.rest) 1 y w v) k)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ W, Pf Δ (finite W) 0 → Pf Δ (accepts (combined Rest.rest) W) 0 →
      Pf Δ (entryF 1 W (f x) (f w) (f u)) 3436 →
      Pf Δ (entryF 1 W (f y) (f w) (f v)) 3436 → Pf Δ .bot d) :
    Pf Γ .bot (e+(k+(max (24+2^225) d+1000)+200)+200) := by
  refine withHit (d:=k+(max (24+2^225) d+1000)+200) (by decide : 1 ≤ 1) left ?_
  intro m Δ f h A fa va l
  have p := carry h right
  rw [canHitMap] at p
  refine withHit (d:=max (24+2^225) d+1000) (by decide : 1 ≤ 1) p ?_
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
  exact go (Force.comp b' t₂) W fw ok (merge.left.liftEntry (by decide : 1 ≤ 1) lt)
    (merge.right.liftEntry (by decide : 1 ≤ 1) rt)

private theorem denyAt {P : HF.Formula n} (a : Pf Γ (P.imp .bot) 0) (h : Pf Γ P d) :
    Pf Γ .bot (d+1) := pad (ap a h) (by omega)

theorem binaryHit (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (gate : GateKind) (tag : Pf Γ (numeralF t gate.tag) 0)
    (link : Pf Γ (pairF x y r) 0) (pr : Pf Γ (pairF t r a) 0)
    (na : Pf Γ (number a) 0) (nw : Pf Γ (number w) 0) (no : Pf Γ (number o) 0)
    (one : Pf Γ (numeralF i 1) 0) (bit : Pf Γ (gate.bit o u v i) d)
    (left : Pf Γ (CanHit (combined Rest.rest) 1 x w u) e)
    (right : Pf Γ (CanHit (combined Rest.rest) 1 y w v) k) :
    Pf Γ (CanHit (combined Rest.rest) 1 a w o) (d+e+k+2^237+10000) := by
  let L := (CanHit (combined Rest.rest) 1 a w o).imp .bot
  let j := Force.addContext Γ L
  have bad : Pf (L::Γ) .bot (e+(k+(d+2^237+5000)+200)+200) := by
    refine pad (withBoth (d:=d+3600+2^237+1) (book.map j) reg
      (extra L left) (extra L right) ?_) (by omega)
    intro z Ξ t₁ c W fw ok lt rt
    have m₀ := Force.comp j c
    have eq := carry m₀ bit
    rw [bitMap] at eq
    have out := binaryOnTable (book.map m₀) reg add gate (Row.MP.Tag.mapLit m₀ tag)
      (Row.MP.Tag.mapPair m₀ link) (Row.MP.Tag.mapPair m₀ pr)
      (Row.MP.numMap m₀ na) (Row.MP.numMap m₀ nw) (Row.MP.numMap m₀ no)
      (Row.MP.Tag.mapLit m₀ one) eq fw ok
      lt rt
    have deny := carry c (get (Γ:=L::Γ) (p:=L) (d:=0) List.mem_cons_self)
    unfold L at deny
    rw [rename,canHitMap] at deny
    exact denyAt deny out
  have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=1) (by decide) a w o
  apply bad.impI.classical.enlarge _ (by omega)
  simp only [price,K,L,depth];omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
