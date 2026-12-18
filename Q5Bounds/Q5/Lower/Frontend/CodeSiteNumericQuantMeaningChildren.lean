import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericQuantMeaningSign
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderChildren
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingValues
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqHitBind
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitConnectives

/-! # Producing the finite table of signed body answers

The all-children branch specialises the decoder at the stack in the
prefix induction. In the one-child branch an arbitrary live assignment
at the chosen index first determines the bound test and body sign.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap numMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapLit)
open private Line.rename_number Line.rename_num Line.rename_pair Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ τ A S T h l c r : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
  {η : Nat → Fin n} {all value : Bool}
attribute [local irreducible] combined Rest.rest

local notation "sign" => Row.Propositional.signed

variable {P Q : HF.Formula n}

def binderGate (all : Bool) : GateKind := if all then .arrow else .both

def matrix (all : Bool) (i u : Fin n) (P : HF.Formula n) :=
  if all then (HF.Formula.mem i u).imp P else andF (.mem i u) P

theorem matrixSize (all : Bool) (i u : Fin n) (sm : depth P ≤ 200) :
    depth (matrix all i u P) ≤ 210 := by
  cases all <;> simp only [matrix,↓reduceIte,Bool.false_eq_true,depth_and,depth] <;> omega

theorem moveSign (value : Bool) (h : Bi Γ P Q K d) (a : Pf Γ (sign value P) e)
    (sp : depth P ≤ 1000) (sq : depth Q ≤ 1000) :
    Pf Γ (sign value Q) (max d e + 10) := by
  cases value
  · exact pad (h.not.use a (by simp only [GuardRewrite.neg,price,K,depth];omega)) (by omega)
  · exact pad (h.use a (by simp only [price,K,depth];omega)) (by omega)

theorem matrixEvery (value : Bool) (sm : depth P ≤ 200)
    (h : Pf Γ (sign value (matrix value i u P)) d) (hi : Pf Γ (.mem i u) 0) :
    Pf Γ (sign value P) (d+40) := by
  cases value
  · have y : Pf (P::Γ) (andF (.mem i u) P) 24 :=
      (extra P hi).andI (get List.mem_cons_self) (by simp only [price,K,depth_and,depth];omega)
    exact (ap (extra P h) y).impI.enlarge (by simp only [price,K,depth];omega) (by omega)
  · exact pad (ap h hi) (by omega)

theorem matrixOne (value : Bool) (sm : depth P ≤ 200)
    (h : Pf Γ (sign value (matrix (!value) i u P)) d) :
    Pf Γ (.mem i u) (d+40) ∧ Pf Γ (sign value P) (d+40) := by
  cases value
  · let M := HF.Formula.mem i u
    have no : Pf Γ ((M.imp P).imp .bot) d := h
    have bad : Pf ((P.imp .bot)::M::(M.imp .bot)::Γ) .bot 1 :=
      ap (get (d:=0) (p:=M.imp .bot) (.tail _ (.tail _ List.mem_cons_self)))
        (get (d:=0) (.tail _ List.mem_cons_self))
    have f : Pf ((M.imp .bot)::Γ) (M.imp P) 16 :=
      bad.impI.classical.impI.enlarge (by simp only [price,K,depth,M];omega) (by decide)
    have t : Pf (P::Γ) (M.imp P) 2 :=
      (get (Γ:=M::P::Γ) (p:=P) (d:=0) (.tail _ List.mem_cons_self)).impI.enlarge
        (by simp only [price,K,depth,M];omega) le_rfl
    exact ⟨(ap (extra _ no) f).impI.classical.enlarge (of_decide_eq_true rfl) (by omega),
      (ap (extra _ no) t).impI.enlarge (by simp only [price,K,depth];omega) (by omega)⟩
  · have w : Pf Γ (andF (.mem i u) P) d := h
    have r : price (andF (.mem i u) P) ≤ K := by simp only [price,K,depth_and,depth];omega
    exact ⟨pad (w.left r) (by omega),pad (w.right r) (by omega)⟩

def MatrixRead (Γ : List (HF.Formula n)) (all : Bool) (U D p q σ u : Fin n) (d : Nat) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i τ, Pf Δ (number i) 0 → Pf Δ (.mem i (f U)) 0 →
      Pf Δ (.mem τ (f U)) 0 → Pf Δ (ordered i (f σ) τ) 0 →
      Bi Δ (onHead (f U) (f D) (f p) (f σ) i)
        (matrix all i (f u) (onHead (f U) (f D) (f q) (f σ) i)) K d

theorem MatrixRead.map (a : MatrixRead Γ all U D p q σ u d) (e : Force.extend g Γ Δ) :
    MatrixRead Δ all (g U) (g D) (g p) (g q) (g σ) (g u) d :=
  fun j => a (Force.comp e j)

theorem readMatrixAt (all : Bool) (B : Ground Γ U) (ord : Pf Γ (ordered i σ τ) 0)
    (branch : Bi Γ (sat U D p τ) ((binderGate all).rel (sat U D h τ) (sat U D q τ)) K (2^234))
    (guard : Bi Γ (sat U D h τ) (.mem i u) K d) :
    Bi Γ (onHead U D p σ i) (matrix all i u (onHead U D q σ i)) K
      (max d (2^234)+100) := by
  have head := satOnHead (D:=D) (p:=p) B ord
  have tail := satOnHead (D:=D) (p:=q) B ord
  have both : Bi Γ ((binderGate all).rel (sat U D h τ) (sat U D q τ))
      (matrix all i u (onHead U D q σ i)) K (max d 11000+20) := by
    cases all
    · exact (guard.and tail).pad (by omega)
    · exact (guard.imp tail).pad (by omega)
  have s := (gateSize (binderGate all) U D h q τ).trans (show 1000 ≤ 2000 by decide)
  have l := (onHeadSize U D p σ i).trans (show 200 ≤ 2000 by decide)
  have a := Tag.bridge head.symm branch l (by rw [satDepth];decide) s
  exact (Tag.bridge a both l s ((matrixSize _ _ _ (onHeadSize ..)).trans (by decide))).pad (by omega)

def BodyAssignments (Γ : List (HF.Formula n)) (U T σ N z a : Fin n) (d : Nat) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i r τ, Pf Δ (number i) 0 → Pf Δ (number r) 0 → Pf Δ (pairF i (f a) r) 0 →
      Pf Δ (.mem i (f U)) 0 → Pf Δ (.mem τ (f U)) 0 → Pf Δ (ordered i (f σ) τ) 0 →
      Pf Δ (Assigned (combined Rest.rest) (f T) τ (f N) (f z) r) d

theorem BodyAssignments.map (a₀ : BodyAssignments Γ U T σ N z a d) (e : Force.extend g Γ Δ) :
    BodyAssignments Δ (g U) (g T) (g σ) (g N) (g z) (g a) d :=
  fun j => a₀ (Force.comp e j)

def WithChildren (Γ : List (HF.Formula n)) (many : Bool) (y a u b : Fin n) (d : Nat) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ W, Pf Δ (finite W) 0 → Pf Δ (accepts (combined Rest.rest) W) 0 →
      Pf Δ (Rest.children many W (f y) (f a) (f u) (f b)) 72 → Pf Δ .bot d

theorem WithChildren.map (a₀ : WithChildren Γ all y a u b d) (e : Force.extend g Γ Δ) :
    WithChildren Δ all (g y) (g a) (g u) (g b) d :=
  fun j => a₀ (Force.comp e j)

theorem signedRenaming (value : Bool) (f : Fin n → Fin m) (P : HF.Formula n) :
    rename f (sign value P) = sign value (rename f P) := by cases value <;> rfl

abbrev binderWork := 2^238 + 2^235 + 100
variable (site : GrammarSite Γ G s Λ A H S) (body : BodyRow Γ S H N z y q b value)
    (live : Pf Γ (.mem σ (s 2)) 0) (na : Pf Γ (number a) 0)
    (assign : BodyAssignments Γ (s 2) (s 4) σ N z a (2^238))

include site body live na assign

theorem everyAnswer (nu : Pf Γ (number u) 0)
    (read : MatrixRead Γ value (s 2) (s 3) p q σ u binderWork)
    (status : Pf Γ (sign value (quantified value (s 2) (s 3) p σ)) (2^236+20030))
    (go : WithChildren Γ true y a u b (2^238)) :
    Pf Γ .bot (binderWork+50000) := by
  have packet : Pf Γ (Prefix.packet true y a u b) (binderWork+41000) := by
    refine pad (BodyRow.every (d:=2^238) (j:=binderWork+100) site body live na.arithmetic nu ?_)
      (by decide)
    intro m Δ f e i r τ ni hi nr pr li lτ ord
    refine ⟨assign e i r τ ni nr pr li lτ ord,?_⟩
    have st := carry e status
    rw [signedRenaming,quantifiedMap] at st
    have hit := quantHeadAt value st li ni
    have mtx := moveSign value (read e i τ ni li lτ ord) hit
      ((onHeadSize ..).trans (by decide)) ((matrixSize _ _ _ (onHeadSize ..)).trans (by decide))
    have mark := matrixEvery value (onHeadSize ..) mtx hi
    exact pad (moveSign value (satOnHead (site.book.ground.map e) ord).symm mark
      ((onHeadSize ..).trans (by decide)) (by rw [satDepth];decide)) (by decide)
  refine pad (Prefix.unpack (e:=2^238) (Q:=.bot) packet (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f e W fw ok kids
  exact go e W fw ok (pad kids (by decide))

omit na in
private theorem chosenAt (ni : Pf Γ (number i) 0) (hi : Pf Γ (.mem i u) 0)
    (nr : Pf Γ (number r) 0) (pr : Pf Γ (pairF i a r) 0)
    (mark : Pf Γ (sign value (onHead (s 2) (s 3) q σ i)) 0)
    (go : WithChildren Γ false y a u b (2^238)) :
    Pf Γ .bot (2^238+22000) := by
  refine pad (BodyRow.one (Q:=.bot) (d:=2^238) (j:=12000) (e:=2^238)
    (i:=i) (a:=a) (r:=r) (u:=u) site body live ni nr ?_ hi pr (of_decide_eq_true rfl) ?_) (by decide)
  · intro m Θ f j τ li lτ ord
    have st := carry j mark
    rw [signedRenaming,onHeadMap] at st
    exact ⟨assign j (f i) (f r) τ (numMap j ni) (numMap j nr) (mapPair j pr) li lτ ord,
      pad (moveSign value (satOnHead (site.book.ground.map j) ord).symm st
        ((onHeadSize ..).trans (by decide)) (by rw [satDepth];decide)) (by decide)⟩
  · intro m Θ f j W fw ok kids
    exact go j W fw ok kids

private theorem chosenAnswer (ni : Pf Γ (number i) 0) (hi : Pf Γ (.mem i u) 0)
    (mark : Pf Γ (sign value (onHead (s 2) (s 3) q σ i)) 0)
    (go : WithChildren Γ false y a u b (2^238)) :
    Pf Γ .bot (2^238+30000) := by
  refine pad (Row.Rejection.Probe.Logic.Special.Counter.join (d:=2^238+22000) site.book.basis
    ni.arithmetic na.arithmetic ?_) (by decide)
  intro Δ e nr pr
  have st := carry e mark
  rw [signedRenaming,onHeadMap] at st
  exact chosenAt (site.map e) (body.map e) (carry e live) (assign.map e)
    (numMap e ni) (carry e hi) (raise0 nr) (raise0 pr) st (go.map e)

theorem oneAnswer
    (read : MatrixRead Γ (!value) (s 2) (s 3) p q σ u binderWork)
    (status : Pf Γ (sign value (quantified (!value) (s 2) (s 3) p σ)) (2^236+20030))
    (go : WithChildren Γ false y a u b (2^238)) :
    Pf Γ .bot (binderWork+50000) := by
  refine pad (withQuantHead (e:=binderWork+45000) value status ?_) (by decide)
  intro m Δ f e i li ni st
  refine pad (Tag.Scheme.withLivePair (Q:=.bot) (d:=binderWork+44000)
    (site.book.ground.map e) li (carry e live) (of_decide_eq_true rfl) ?_) (by decide)
  intro l Θ g j τ lτ ord
  let k := Force.comp e j
  have hit := carry j st
  rw [signedRenaming,onHeadMap] at hit
  have mtx := moveSign value (read k (g i) τ (numMap j ni) (carry j li) lτ ord) hit
    ((onHeadSize ..).trans (by decide)) ((matrixSize _ _ _ (onHeadSize ..)).trans (by decide))
  obtain ⟨hi,mark⟩ := matrixOne value (onHeadSize ..) mtx
  let L := HF.Formula.mem (g i) (g (f u))
  let P := sign value (onHead (g (f (s 2))) (g (f (s 3))) (g (f q)) (g (f σ)) (g i))
  change Pf Θ L _ at hi
  change Pf Θ P _ at mark
  let x := Force.comp (Force.addContext Θ L) (Force.addContext (L::Θ) P)
  let t := Force.comp k x
  have next : Pf (P::L::Θ) .bot (2^238+30000) :=
    chosenAnswer (site.map t) (body.map t) (carry t live) (numMap t na) (assign.map t)
      (numMap (Force.comp j x) ni) (get (.tail _ List.mem_cons_self))
      (get List.mem_cons_self) (go.map t)
  have hp : depth P ≤ 801 := Row.Propositional.signedSize value ((onHeadSize ..).trans (by decide))
  apply (hi.cut ((extra L mark).cut next)).enlarge _ (by decide)
  simp only [price,K,depth,L]
  omega

theorem signedAnswers (all : Bool) (nu : Pf Γ (number u) 0)
    (read : MatrixRead Γ all (s 2) (s 3) p q σ u binderWork)
    (status : Pf Γ (sign value (quantified all (s 2) (s 3) p σ)) (2^236+20030))
    (go : WithChildren Γ (all == value) y a u b (2^238)) :
    Pf Γ .bot (binderWork+50000) := by
  cases value <;> cases all
  · exact everyAnswer site body live na assign nu read status go
  · exact oneAnswer site body live na assign read status go
  · exact oneAnswer site body live na assign read status go
  · exact everyAnswer site body live na assign nu read status go

omit site body live na assign

/-! # Inverting the binder and its inner connective

The two inversions expose one comparison and one body. Only an actual
number on the live stack requires the comparison's truth equation.
-/
def BoundGuard (Γ : List (HF.Formula n)) (U D H σ z x u : Fin n) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i τ z' o w l h, Pf Δ (number i) 0 → Pf Δ (.mem i (f U)) 0 →
      Pf Δ (.mem τ (f U)) 0 → Pf Δ (ordered i (f σ) τ) 0 →
      Pf Δ (numeralF z' 0) 0 → Pf Δ (numeralF o 1) 0 → Pf Δ (pairF z' o w) 0 →
      LessCode Δ w (f x) l → Pf Δ (entryF 1 (f H) (f z) l h) 0 →
      Bi Δ (sat (f U) (f D) h τ) (.mem i (f u)) K (2^238+2^235)

theorem BoundGuard.map (a₀ : BoundGuard Γ U D H σ z x u) (e : Force.extend g Γ Δ) :
    BoundGuard Δ (g U) (g D) (g H) (g σ) (g z) (g x) (g u) :=
  fun j => a₀ (Force.comp e j)

theorem quantChildren (site : GrammarSite Γ G s Λ A H S) (all value : Bool)
    (code : BindCode Γ all x y c) (live : Pf Γ (.mem σ (s 2)) 0)
    (na : Pf Γ (number a) 0) (nu : Pf Γ (number u) 0)
    (nN : Pf Γ (number N) 0) (nz : Pf Γ (number z) 0) (zero : Pf Γ (numeralF z 0) 0)
    (ny : Pf Γ (number y) 0) (nb : Pf Γ (number b) 0)
    (label : Pf Γ (numeralF b (truthTag value)) 0)
    (source : Pf Γ (entryF 1 S N z y) 0)
    (row : Pf Γ (entryF 1 H z c p) 0)
    (status : Pf Γ (sign value (sat (s 2) (s 3) p σ)) 0)
    (assign : BodyAssignments Γ (s 2) (s 4) σ N z a (2^238))
    (guard : BoundGuard Γ (s 2) (s 3) H σ z x u)
    (go : WithChildren Γ (all == value) y a u b (2^238)) :
    Pf Γ .bot (binderWork+200000) := by
  obtain ⟨t,z₀,k,z',o,w,l,m,q,v,tag,_,op,zero',one,vr,less,args,body,sort,root⟩ := code
  refine pad (Index.Emit.quant (d:=binderWork+120000) site.book.basis site.fixed
    all tag zero root sort row ?_) (by decide)
  intro m' Δ f e η a₀ _ rq qv qe
  have hop : Pf Γ (numeralF k (binderGate all).tag) 0 := by cases all <;> exact op
  have low : (binderGate all).tag ∈ [5,6,7,8] := by cases all <;> decide
  refine Index.Emit.binary (d:=binderWork+50000) (site.book.basis.map e) (site.fixed.map e)
    (binderGate all).tag low (mapLit e hop) (mapPair e body) (mapPair e args)
    (mapLit e zero) rq ?_
  intro n' Θ g j ξ _ _ np rowL rowB val eq
  let r := Force.comp e j
  have B := site.map r
  have st := carry r status
  have src := carry r source
  rw [signedRenaming,satMap] at st
  rw [entryMap] at src
  have quant := quantStatus all B.book B.add (carry r live) (qv.map j) (carry j qe)
  have read := moveSign value quant st (by rw [satDepth];decide)
    ((quantifiedSize ..).trans (by decide))
  have br : BodyRow Θ ((g ∘ f) S) ((g ∘ f) H) ((g ∘ f) N) ((g ∘ f) z) ((g ∘ f) y) (ξ 19)
      ((g ∘ f) b) value :=
    ⟨numMap r nN,numMap r nz,mapLit r zero,numMap r ny,np,numMap r nb,mapLit r label,src,rowB⟩
  refine signedAnswers B br (carry r live) (numMap r na) (assign.map r) all
    (numMap r nu) ?_ read (go.map r)
  intro o' Ψ h a i τ ni li lτ ord
  let J := Force.comp r a
  have bl := carry a rowL
  rw [entryMap] at bl
  have lt := guard J i τ _ _ _ _ _ ni li lτ ord (mapLit J zero') (mapLit J one)
    (mapPair J vr) (less.map J) bl
  have C := site.map J
  have out := binaryStatus (D:=h (g (f (s 3)))) C.book.basis C.book.ground lτ
    (binderGate all) (val.map a) (carry a eq)
  exact readMatrixAt all C.book.ground ord out lt

theorem answerAtBound (site : GrammarSite Γ G s Λ A H S) (all : Bool)
    (code : BindCode Γ all x y c) (live : Pf Γ (.mem σ (s 2)) 0)
    (nz : Pf Γ (number z) 0) (ny : Pf Γ (number y) 0) (nc : Pf Γ (number c) 0)
    (na : Pf Γ (number a) 0) (no : Pf Γ (number o) 0) (nN : Pf Γ (number N) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF i 1) 0)
    (source : Pf Γ (entryF 1 S N z y) 0)
    (row : Pf Γ (entryF 1 H z c p) 0)
    (pr₁ : Pf Γ (pairF z a r) 0) (pr₂ : Pf Γ (pairF z r h) 0)
    (nu : Pf Γ (number u) 0) (term : Pf Γ (CanHit (combined Rest.rest) 0 x h u) 0)
    (assign : BodyAssignments Γ (s 2) (s 4) σ N z a (2^238))
    (guard : BoundGuard Γ (s 2) (s 3) H σ z x u) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) c p σ a o) (2^238+2^236) := by
  refine pad (bySign (d:=binderWork+210000) ?_) (by decide)
  intro value Δ e st bit
  let b := if value then i else z
  have label : Pf Γ (numeralF b (truthTag value)) 0 := by
    unfold b
    cases value
    · exact zero
    · exact one
  have nb := Row.Rejection.Probe.literalNumber site.book.basis.facts
    (by cases value <;> decide) label.arithmetic
  have nb' : Pf Γ (number b) 900 := nb.enlarge (by decide) (by cases value <;> decide)
  let L := (CanHit (combined Rest.rest) 1 c a o).imp .bot
  let P := number b
  let R := P::L::Δ
  let j := Force.comp (Force.addContext Δ L) (Force.addContext (L::Δ) P)
  let w := Force.comp e j
  have bad : Pf R .bot (binderWork+200000) := by
    have src := carry w source
    have out := carry w row
    rw [entryMap] at src out
    refine quantChildren (site.map w) all value (code.map w) (carry w live)
      (numMap w na) (numMap w nu) (numMap w nN) (numMap w nz) (mapLit w zero)
      (numMap w ny) (b:=b) (get List.mem_cons_self) (mapLit w label) src out
      (extra P (extra L st)) (assign.map w) (guard.map w) ?_
    intro m Θ f k W fw ok kids
    let t := Force.comp w k
    have deny := carry k (get (Γ:=R) (p:=L) (d:=0) (.tail _ List.mem_cons_self))
    have bound := carry t term
    rw [canHitMap] at bound
    unfold L at deny
    rw [rename,canHitMap] at deny
    have bp : f b = if value then f i else f z := by unfold b; cases value <;> rfl
    rw [bp] at kids
    have hit := binderHit (site.book.map t) site.reg site.add all value (code.map t)
      (numMap t nc) (numMap t na) (numMap t no) (mapLit (Force.comp j k) bit)
      (mapLit t zero) (mapLit t one) (mapPair t pr₁) (mapPair t pr₂) bound fw ok kids
    exact pad (ap deny hit) (by decide)
  have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=1) (by decide) c a o
  apply (bad.inlineProof (extra L (numMap e nb'))).impI.classical.enlarge _ (by decide)
  simp only [price,K,L,depth];omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
