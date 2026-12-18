import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericDoubleBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccBody

/-! # Shifting an arbitrary internal slot by two

The graph for the numeral two exposes the predecessor one. We compute
the first increment and then use functionality of addition to identify
the second increment with the output already in the row.
-/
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
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open MatrixEval (E)
open Q5Bounds.Choice.Relativize (rel)
open SetArithmetic (two)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.neg MatrixEval.RejectRoot.Numeric.Emit.ex
  MatrixEval.RejectRoot.Numeric.Emit.conj from Q5Bounds.Q5.Lower.RootMatch
variable {η : Nat → Fin n} {α β : E} {P : HF.Formula n} {p' h' : Fin n}
variable {l r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ τ₁ τ₂ : Fin n} {mul : Bool}
open DecoderArithmetic

private theorem secondStep (A : Base Γ) (l : Pf Γ (plus r x j) 0)
    (s : Pf Γ (successor x o) 0) (sum : Pf Γ (plus r o r') 0)
    (v : Pf Γ (successor j y) 0) : Pf Γ (successor j r') 23000 := by
  have q := Unpair.advanceSum (x:=r) (i:=x) (z:=j) (j:=o) (v:=y)
    A.facts.data l.arithmetic s.arithmetic v.arithmetic
  have eq := Unpair.LeftProof.sameAdd (x:=r) (y:=o) (u:=y) (v:=r')
    A.facts.data A.facts.compare (AddSeed.pad q (by decide)) sum.arithmetic
  have E := A.facts.data.basis.env
  have ag : AddAdvance.Agree Γ (two j y) (two j r') 22100 := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
    · exact ⟨AddSeed.pad (E.refl _) (by decide),AddSeed.pad (E.refl _) (by decide)⟩
    exact ⟨AddSeed.pad eq (by decide),AddSeed.pad (E.symm eq) (by decide)⟩
  have h := AddAdvance.congrFull E (successor 0 1) (by decide +kernel) _ _ ag (by decide)
  exact (AddSeed.ap h (v.arithmetic (e:=0))).enlarge (by decide) (by decide +kernel)

theorem readSecond (A : Base Γ) (nr : Pf Γ (number r) 0)
    (nj : Pf Γ (number j) 0) (step : Pf Γ (successor r j) 0)
    (two : Pf Γ (numeralF o 2) 0) (sum : Pf Γ (plus r o r') 0) :
    Pf Γ (successor j r') 40000 := by
  rw [numeralF] at two
  refine pad (Row.Unary.Alignment.takeBoth (d:=39000) two (by simp only [numeralF,depth_ex,depth_and,AddAdvance.succDepth];exact of_decide_eq_true rfl)
    (by rw [AddAdvance.succDepth];decide) ?_) (by decide)
  intro Δ f one succ
  have l := plusOne (A.map f) one (Row.MP.numMap f nr) (v:=j.succ) (carry f step)
  refine pad (withSuccAt (d:=37000) (A.map f) (Row.MP.numMap f nj)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ i _ next
  let L := plus r.succ.succ ((0 : Fin (n+1)).succ) j.succ.succ
  have h := Force.comp f i
  have sum' := carry h sum
  rw [Line.rename_plus] at sum'
  have k := secondStep ((A.map h).map (Force.addContext Θ L))
    (x:=((0 : Fin (n+1)).succ)) (j:=j.succ.succ) (o:=o.succ.succ) (r:=r.succ.succ)
    (y:=0) (get List.mem_cons_self) (extra L (carry i succ)) (extra L sum') (extra L next)
  have l' := carry i l
  rw [Line.rename_plus] at l'
  exact pad (k.inlineProof l') (by decide)

open private pushValue from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitPushBase

theorem moveOne (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (ord : Pf Γ (ordered a τ τ') 0)
    (fresh : Pf Γ (.mem τ' (s 2)) 0)
    (nr : Pf Γ (number r) 0) (nr' : Pf Γ (number r') 0)
    (step : Pf Γ (successor r r') 0)
    (val : Pf Γ (variableValue (s 2) (s 4) τ r y) d) :
    Pf Γ (variableValue (s 2) (s 4) τ' r' y) (max d (2^233)+50) := by
  let P := variableValue (s 2) (s 4) τ r y
  have a := pushValue (v:=y) (B.map (Force.addContext Γ P)) add (extra P live) (extra P ord)
    (extra P fresh) (extra P nr) (extra P nr') (extra P step) (get List.mem_cons_self)
  have q := a.right (Strong.fit (by rw [depth_and,depth,valueSize];decide))
  exact (val.cut q).enlarge (by simp only [K,price,depth,valueSize];decide) (by omega)

theorem previousHead (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a τ τ₁) 0) (fresh : Pf Γ (.mem τ₁ (s 2)) 0)
    (ord' : Pf Γ (ordered b τ₁ τ₂) 0) (last : Pf Γ (.mem τ₂ (s 2)) 0)
    (nr : Pf Γ (number r) 0) (lit : Pf Γ (numeralF r 1) 0) :
    Pf Γ (variableValue (s 2) (s 4) τ₂ r a) (2^234+15000) := by
  rw [numeralF] at lit
  refine pad (Row.Unary.Alignment.takeBoth (d:=2^234+14000) lit (by simp only [numeralF,depth_ex,depth_and,AddAdvance.succDepth];exact of_decide_eq_true rfl)
    (by rw [valueSize];decide) ?_) (by decide)
  intro Δ f zero step
  have l := carry f ord
  have u := carry f ord'
  rw [Order.renameOrdered] at l u
  let N := number (0 : Fin (n+1))
  have C := B.map f
  have j := Force.addContext Δ N
  have q : Pf (N::Δ) N 0 := get List.mem_cons_self
  have first := headValue (C.map j) add (extra N (carry f live)) (extra N (carry f arg))
    (extra N l) (extra N (carry f fresh)) q (extra N zero)
  have second := moveOne (C.map j) add (extra N (carry f fresh)) (extra N u)
    (extra N (carry f last)) q (extra N (Row.MP.numMap f nr)) (extra N step) first
  have nz := (Row.Rejection.Probe.literalNumber C.basis.facts (by decide : 0 ≤ 31)
    (zero.arithmetic (e:=24))).enlarge (show AddSeed.K ≤ K by decide) le_rfl
  rw [valueMap]
  exact (nz.cut second).enlarge (by simp only [K,price,depth,AddAdvance.numDepth,valueSize];decide)
    (by decide)

theorem moveTwo (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0)
    (ord : Pf Γ (ordered a τ τ₁) 0) (fresh : Pf Γ (.mem τ₁ (s 2)) 0)
    (ord' : Pf Γ (ordered b τ₁ τ₂) 0) (last : Pf Γ (.mem τ₂ (s 2)) 0)
    (nr : Pf Γ (number r) 0) (nr' : Pf Γ (number r') 0)
    (two : Pf Γ (numeralF o 2) 0) (sum : Pf Γ (plus r o r') 0)
    (val : Pf Γ (variableValue (s 2) (s 4) τ r y) (2^234)) :
    Pf Γ (variableValue (s 2) (s 4) τ₂ r' y) (2^234+3000) := by
  refine pad (withSuccAt (d:=2^234+1500) B.basis nr (by rw [valueSize];decide) ?_) (by decide)
  intro Δ f nj step
  have l := carry f ord
  have u := carry f ord'
  have v := carry f val
  have w := carry f sum
  rw [Order.renameOrdered] at l u
  rw [valueMap] at v
  rw [Line.rename_plus] at w
  have k := readSecond (B.map f).basis (Row.MP.numMap f nr) nj step (mapLit f two) w
  have first := moveOne (B.map f) add (carry f live) l (carry f fresh)
    (Row.MP.numMap f nr) nj step v
  let P := successor 0 r'.succ
  have j := Force.addContext Δ P
  have second := moveOne ((B.map f).map j) add (extra P (carry f fresh)) (extra P u)
    (extra P (carry f last)) (extra P nj) (extra P (Row.MP.numMap f nr'))
    (get List.mem_cons_self) (extra P first)
  rw [valueMap]
  exact (k.cut second).enlarge (by simp only [K,price,depth,AddAdvance.succDepth,valueSize];decide)
    (by decide)

theorem twoTracks (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a τ τ₁) 0) (fresh : Pf Γ (.mem τ₁ (s 2)) 0)
    (arg' : Pf Γ (.mem b (s 2)) 0)
    (ord' : Pf Γ (ordered b τ₁ τ₂) 0) (last : Pf Γ (.mem τ₂ (s 2)) 0)
    (nr : Pf Γ (number r) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0)
    (two : Pf Γ (numeralF o 2) 0) (sum : Pf Γ (plus r o r') 0) :
    Pf Γ (Tracks (s 2) (s 4) σ τ₂ N w r') (2^235+50000) := by
  refine pad (withSuccAt (d:=2^235+48000) B.basis nr
    ((tracksSize ..).trans (by decide)) ?_) (by decide)
  intro Δ f nj step
  have l := carry f ord
  have u := carry f ord'
  have v := carry f tr
  have w' := carry f sum
  rw [Order.renameOrdered] at l u
  rw [tracksMap] at v
  rw [Line.rename_plus] at w'
  have k := readSecond (B.map f).basis (Row.MP.numMap f nr) nj step (mapLit f two) w'
  have first := pushTracks (B.map f) add (carry f live) (carry f arg) l (carry f fresh) v step
  let P := successor 0 r'.succ
  let R := Tracks (s 2).succ (s 4).succ σ.succ τ₁.succ N.succ w.succ 0
  have j := Force.comp (Force.addContext Δ R) (Force.addContext _ P)
  have second := pushTracks ((B.map f).map j) add (extra P (extra R (carry f fresh)))
    (extra P (extra R (carry f arg'))) (extra P (extra R u))
    (extra P (extra R (carry f last))) (σ:=σ.succ) (N:=N.succ) (w:=w.succ) (r:=0) (r':=r'.succ)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  rw [tracksMap]
  have a := second.inlineProof (extra R k)
  have s₁ : depth R ≤ 250 := tracksSize ..
  have s₂ := tracksSize (s 2).succ (s 4).succ σ.succ τ₂.succ N.succ w.succ r'.succ
  exact (first.cut a).enlarge (by simp only [K,price,depth,Function.comp_apply,id_eq];unfold R at s₁;omega) (by decide)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

