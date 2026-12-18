import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericArithmeticHitBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericDoubleBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccTotal

/-! # Addition and multiplication on every eligible numerical assignment

The child answers can have different witnessing tables. After merging
the tables, the same arithmetic graph justifies the parent at each
assignment. The addition law uses one witness for both occurrences
of the numeral two, so first identify the two code labels.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open Row.MP.Witness.Reach (Base)
open private Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Rest.Arithmetic.addSlots Rest.Arithmetic.mulSlots
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRestArith
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {a b c u v w t x y z o l r W N σ : Fin n} {mul : Bool}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)} {Q : HF.Formula n}
attribute [local irreducible] combined Rest.rest

theorem withDoubleAt (A : Base Γ) (mul : Bool)
    (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (sz : depth Q ≤ 2000)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ (number 0) 0 → Pf Δ (Arithmetic.op mul u.succ v.succ 0) 0 →
      Pf Δ (rename Fin.succ Q) d) :
    Pf Γ Q (d+3100) := by
  have h : Pf Γ (ex (andF (number 0) (Arithmetic.op mul u.succ v.succ 0))) 3000 := by
    cases mul
    · exact (A.facts.data.sum nu.arithmetic nv.arithmetic).enlarge (by decide) (by decide)
    · exact (A.facts.data.mulAt nu.arithmetic nv.arithmetic).enlarge (by decide) (by decide)
  have sm := Arithmetic.opSmall mul u.succ v.succ 0
  exact pad (Row.Unary.Alignment.takeBoth h
    (by rw [depth_ex,depth_and,AddAdvance.numDepth];omega) sz go) (by omega)

/-- A literal in the first coordinate can use any witness of its numeral. -/
theorem changePairTag (A : Base Γ) (bound : k ≤ 31)
    (u : Pf Γ (numeralF a k) 0) (v : Pf Γ (numeralF b k) 0)
    (pr : Pf Γ (pairF a y z) 0) : Pf Γ (pairF b y z) (2^229) := by
  have same := Policy.sameLit A bound u v
  have eq : Order.AtRank.Agree K Γ (three a y z) (three b y z) (70000+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad same (by decide),Order.AtRank.symm (by decide) A.eq same⟩
    · have h := Order.AtRank.refl (k:=K) (by decide) A.eq y
      exact ⟨pad h (by decide),pad h (by decide)⟩
    have h := Order.AtRank.refl (k:=K) (by decide) A.eq z
    exact ⟨pad h (by decide),pad h (by decide)⟩
  have h := Order.AtRank.congr A.eq (pairF 0 1 2)
    (by rw [Row.MP.Tag.size];decide) _ _ eq (by decide)
  rw [Line.rename_pair,Line.rename_pair,Row.MP.Tag.size] at h
  exact pad (ap h pr) (by decide)

private theorem addOnTable (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (code : DoubleCode Γ false x y l z o t a b c)
    (third : Pf Γ (pairF t b c) 0)
    (nl : Pf Γ (number l) 0) (nr : Pf Γ (number r) 0) (nw : Pf Γ (number w) 0)
    (step : Pf Γ (Arithmetic.op false u v w) 0)
    (fw : Pf Γ (finite W) 0) (ok : Pf Γ (accepts (combined Rest.rest) W) 0)
    (left : Pf Γ (entryF 0 W x r u) 3436) (right : Pf Γ (entryF 0 W y r v) 3436) :
    Pf Γ (CanHit (combined Rest.rest) 0 l r w) (3600+2^237) := by
  let ρ := Rest.Arithmetic.addSlots W x y r w z t a b c l
  have input : Policy.Input .add Γ ρ := by
    change Policy.assumptions Γ ρ 6 Rest.addBody
    simp only [Rest.addBody,Rest.guard,List.foldr,Rest.Guard.test,Policy.assumptions,
      Line.rename_num,Line.rename_pair]
    exact ⟨code.zero,code.two,code.first,code.second,third,code.code,trivial⟩
  have out : Pf Γ (rename ρ Policy.add.result) 3600 := by
    change Pf Γ (rename ρ (Rest.Kind.add.two 10 9 8 7 6 5)) _
    rw [Rest.Kind.twoMap]
    exact twoResult .add (o:=z) (b:=w) (u:=u) (v:=v) step left right
  exact input.hit B reg.union add (W:=W) rfl nl.arithmetic nr.arithmetic nw.arithmetic fw ok out

private theorem mulOnTable (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (code : DoubleCode Γ true x y l z o t a b c)
    (nl : Pf Γ (number l) 0) (nr : Pf Γ (number r) 0) (nw : Pf Γ (number w) 0)
    (step : Pf Γ (Arithmetic.op true u v w) 0)
    (fw : Pf Γ (finite W) 0) (ok : Pf Γ (accepts (combined Rest.rest) W) 0)
    (left : Pf Γ (entryF 0 W x r u) 3436) (right : Pf Γ (entryF 0 W y r v) 3436) :
    Pf Γ (CanHit (combined Rest.rest) 0 l r w) (3600+2^237) := by
  let ρ := Rest.Arithmetic.mulSlots W x y r w z t o a b c l
  have input : Policy.Input .mul Γ ρ := by
    change Policy.assumptions Γ ρ 7 Rest.mulBody
    simp only [Rest.mulBody,Rest.guard,List.foldr,Rest.Guard.test,Policy.assumptions,
      Line.rename_num,Line.rename_pair]
    exact ⟨code.zero,code.two,code.op,code.first,code.second,code.third,code.code,trivial⟩
  have out : Pf Γ (rename ρ Policy.mul.result) 3600 := by
    change Pf Γ (rename ρ (Rest.Kind.mul.two 11 10 9 8 7 6)) _
    rw [Rest.Kind.twoMap]
    exact twoResult .mul (o:=z) (b:=w) (u:=u) (v:=v) step left right
  exact input.hit B reg.union add (W:=W) rfl nl.arithmetic nr.arithmetic nw.arithmetic fw ok out

private theorem doubleOnTable (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (code : DoubleCode Γ mul x y l z o t a b c)
    (nl : Pf Γ (number l) 0) (nr : Pf Γ (number r) 0) (nw : Pf Γ (number w) 0)
    (step : Pf Γ (Arithmetic.op mul u v w) 0)
    (fw : Pf Γ (finite W) 0) (ok : Pf Γ (accepts (combined Rest.rest) W) 0)
    (left : Pf Γ (entryF 0 W x r u) 3436) (right : Pf Γ (entryF 0 W y r v) 3436) :
    Pf Γ (CanHit (combined Rest.rest) 0 l r w) (2^237+3603) := by
  cases mul
  · let P := pairF t b c
    have i := Force.addContext Γ P
    have h := addOnTable (B.map i) reg add (code.map i) (get List.mem_cons_self)
      (extra P nl) (extra P nr) (extra P nw) (extra P step) (extra P fw) (extra P ok)
      (extra P left) (extra P right)
    have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=0) (by decide) l r w
    have tag := changePairTag B.basis (by decide : 2 ≤ 31) code.op code.two code.third
    apply (tag.cut h).enlarge _ (by decide)
    simp only [price,depth,Row.MP.Tag.size,K,id_eq]
    omega
  · exact pad (mulOnTable B reg add code nl nr nw step fw ok left right) (by decide)

theorem doubleHit (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (code : DoubleCode Γ mul x y l z o t a b c)
    (nl : Pf Γ (number l) 0) (nr : Pf Γ (number r) 0) (nw : Pf Γ (number w) 0)
    (step : Pf Γ (Arithmetic.op mul u v w) 0)
    (left : Pf Γ (CanHit (combined Rest.rest) 0 x r u) e)
    (right : Pf Γ (CanHit (combined Rest.rest) 0 y r v) k) :
    Pf Γ (CanHit (combined Rest.rest) 0 l r w) (e+k+2^237+6000) := by
  let L := (CanHit (combined Rest.rest) 0 l r w).imp .bot
  let i := Force.addContext Γ L
  have bad : Pf (L::Γ) .bot (e+k+2^237+5100) := by
    refine pad (withBothTerms (d:=2^237+3604) (B.map i) reg
      (extra L left) (extra L right) ?_) (by omega)
    intro m Δ f j W fw ok lt rt
    have h := Force.comp i j
    have eq := carry h step
    rw [Arithmetic.opMap] at eq
    have out := doubleOnTable (B.map h) reg add (code.map h)
      (Row.MP.numMap h nl) (Row.MP.numMap h nr) (Row.MP.numMap h nw) eq fw ok lt rt
    have deny := carry j (get (Γ:=L::Γ) (p:=L) (d:=0) List.mem_cons_self)
    unfold L at deny
    rw [rename,canHitMap] at deny
    exact ap deny out
  have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=0) (by decide) l r w
  apply bad.impI.classical.enlarge _ (by omega)
  simp only [price,K,L,depth]
  omega

theorem doubleTotal (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (code : DoubleCode Γ mul x y l z o t a b c)
    (nl : Pf Γ (number l) 0) (_nu : Pf Γ (number u) 0) (_nv : Pf Γ (number v) 0)
    (nw : Pf Γ (number w) 0) (step : Pf Γ (Arithmetic.op mul u v w) 0)
    (left : Pf Γ (total (combined Rest.rest) (s 2) (s 4) σ N r x u) 0)
    (right : Pf Γ (total (combined Rest.rest) (s 2) (s 4) σ N r y v) 0) :
    Pf Γ (total (combined Rest.rest) (s 2) (s 4) σ N r l w) (2^237+10000) := by
  let L := HF.Formula.mem 0 (s 2).succ
  let Z := number (0 : Fin (n+1))
  let A := Assigned (combined Rest.rest) (s 4).succ σ.succ N.succ r.succ 0
  let Δ := L :: Γ.map (rename Fin.succ)
  have h := Force.comp (Strong.bind Γ L)
    (Force.comp (Force.addContext Δ Z) (Force.addContext (Z::Δ) A))
  have tl := carry h left
  have tr := carry h right
  have eq := carry h step
  rw [totalMap] at tl tr
  rw [Arithmetic.opMap] at eq
  have live : Pf (A::Z::Δ) L 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have num : Pf (A::Z::Δ) Z 0 := get (.tail _ List.mem_cons_self)
  have valid : Pf (A::Z::Δ) A 0 := get List.mem_cons_self
  have ans := doubleHit (B.map h) reg add (code.map h) (Row.MP.numMap h nl) num
    (Row.MP.numMap h nw) eq (useTotal tl live num valid) (useTotal tr live num valid)
  exact pad ((done ans).imp.imp.imp.all
    ((totalSize (Prefix.sizeGood.trans (by decide)) (s 2) (s 4) σ N r l w).trans (by decide)))
    (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
