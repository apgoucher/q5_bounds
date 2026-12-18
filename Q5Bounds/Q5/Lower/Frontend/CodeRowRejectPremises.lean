import Q5Bounds.Q5.Lower.Frontend.CodeRowRejectReport

/-! # The numerical premises of a tag report in the opened row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Children (D cap)
open GraphKit (depth depth_and depth_rename)
open SetArithmetic (rename)
open Source.Forcing.Arithmetic.Test (numeralF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt reach)
open private Line.rename_and Line.rename_num Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open private Input.liftClosed from Q5Bounds.Q5.Lower.Frontend.CodeRowInputStep
open Recognize (shape site whereAt fields)
open Quantified (ax)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Ξ : List (HF.Formula 5)}
  {Ω : List (HF.Formula 0)} {s : Fin 6 → Fin n}

theorem root (b : Children.Frame Γ s) :
    D Γ (number (s 5)) 24 ∧ D Γ (pairAt Line.requestRoot (s 1) (s 5)) 48 := by
  have t := b.valid
  unfold Children.book at t
  let f := Atomic.five (s 1) (s 2) (s 3) (s 4) (s 5)
  have h : depth (rename f Line.bookF) ≤ 950 := (depth_rename f _).le.trans Line.book_depth
  unfold Line.bookF at t h
  rw [Line.rename_and] at t h
  obtain ⟨i,j,k⟩ := Quantified.separate t h
  rw [Line.rename_number] at i
  rw [Line.rename_and] at j k
  have a := (Quantified.separate j k).1
  rw [Children.renamePairAt] at a
  exact ⟨i,a⟩

theorem input (b : Children.Frame Γ s) : D Γ (number (s 1)) 24 := by
  have t := b.checked
  have h : price (rename (fun _ => s 1) Line.acceptable) ≤ cap := by
    have w := Line.acceptable_depth245
    rw [price,depth_rename,cap]
    omega
  unfold Children.screen Line.acceptable at t
  unfold Line.acceptable at h
  rw [Line.rename_and,Line.rename_number] at t h
  exact t.left h

theorem renameShape (f : Fin n → Fin m) (t h k v : Fin n) :
    rename f (shape t h k v) = shape (f t) (f h) (f k) (f v) := by
  have a : f ∘ Recognize.layout t h k v = Recognize.layout (f t) (f h) (f k) (f v) :=
    funext (Fin.cases rfl fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i)
  rw [shape,Children.renameFormula,a]
  rfl

/-- Slots are the input, root, root from the table, current line, head,
tag, payload and the numeral 31, in this order. -/
def facts : List (HF.Formula 8) :=
  [number 0, number 1, pairAt Line.requestRoot 0 1, .eq 2 1, number 3,
    pairAt reach 2 3, number 4, number 5, number 6, shape 3 4 5 6,
    numeralF 7 31, .mem 7 5]

def slots : Fin 8 → Fin 17 :=
  Fin.cases 12 (Fin.cases 16 (Fin.cases 7 (Fin.cases 11 (Fin.cases 6
    (SetArithmetic.three 5 4 0)))))

def assumed (Ξ : List (HF.Formula 5)) :=
  HF.Formula.mem 0 5 :: numeralF 0 31 :: whereAt Ξ

theorem atRow (Ξ : List (HF.Formula 5)) : Children.Frame (whereAt Ξ) site :=
  (Row.frame Ξ).map (Recognize.into (opened Ξ) 7 fields)

theorem prior {p : HF.Formula 17} (a : D (whereAt Ξ) p d) (h : d ≤ 288) :
    D (assumed Ξ) p 288 :=
  (Quantified.push (.mem 0 5) (Quantified.push (numeralF 0 31) a)).enlarge le_rfl h

theorem supplyFacts (Ξ : List (HF.Formula 5)) :
    ∀ p ∈ facts, D (assumed Ξ) (rename slots p) 288 := by
  have f := atRow Ξ
  have i := Recognize.into (opened Ξ) 7 fields
  have e := Recognize.carry i (Row.header Ξ).2
  have n := Recognize.carry i (Row.numeric Ξ).1
  have a := Recognize.carry i (Row.details Ξ).path
  rw [Line.rename_number] at n
  rw [Children.renamePairAt] at a
  have b := Recognize.numbers Ξ
  simp only [facts,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,Line.rename_number,Children.renamePairAt,renameShape,Line.rename_num]
  refine ⟨prior (input f) (by decide),prior (root f).1 (by decide),
    prior (root f).2 (by decide),prior e (by decide),prior n (by decide),
    prior a (by decide),prior b.header (by decide),prior b.tag (by decide),
    prior b.payload (by decide),prior b.node (by decide),?_,?_⟩
  · exact (ax (.tail _ List.mem_cons_self)).enlarge le_rfl (Nat.zero_le _)
  · exact (ax List.mem_cons_self).enlarge le_rfl (Nat.zero_le _)

def premises (Ω : List (HF.Formula 0)) :=
  facts ++ (Order.closed 8 NumberSetup.seed :: Ω.map (Order.closed 8))

theorem supplyPremises (i : ∀ p ∈ Ω, Order.closed 5 p ∈ Ξ) :
    ∀ p ∈ premises Ω, D (assumed Ξ) (rename slots p) 288 := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact supplyFacts Ξ p h
  rcases List.mem_cons.mp h with rfl | h
  · rw [Input.liftClosed]
    exact prior (Input.seedFromBook (f:=Atomic.five (site 1) (site 2) (site 3)
      (site 4) (site 5)) (atRow Ξ).valid) le_rfl
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  have u := Input.openedAt Ξ _ (i _ hv)
  rw [Input.liftClosed] at u
  have t := Recognize.into (opened Ξ) 7 fields _ u
  rw [Input.liftClosed] at t ⊢
  exact prior (ax t) (Nat.zero_le _)

open Recognize (rejectAt overflow budget)

/-- The remaining arithmetic task. Its conclusion is the local tag
report alone. Extra inductions can be supplied through Ω. -/
def TagReport (Ω : List (HF.Formula 0)) :=
  D (premises Ω) (alarm 0) (2^245)

private theorem close {p : HF.Formula 17} (t : D (assumed Ξ) p (288+2^245+1375))
    (h : depth p ≤ 2^245) :
    D (whereAt Ξ) ((numeralF 0 31).imp ((HF.Formula.mem 0 5).imp p)) budget := by
  have l : depth (numeralF (0 : Fin 17) 31) ≤ 800 := by decide +kernel
  unfold assumed at t
  apply t.impI.impI.enlarge _ (by decide)
  simp only [price,cap,depth]
  omega

private theorem reportAt (i : ∀ p ∈ Ω, Order.closed 5 p ∈ Ξ) (a : TagReport Ω) :
    D (assumed Ξ) (alarm 12) (288+2^245) := by
  unfold TagReport at a
  have b := a.supply le_rfl (supplyPremises i)
  rw [alarm,Line.rename_comp,
    show slots ∘ (fun _ : Fin 1 => 0) = (fun _ => 12) from rfl] at b
  exact b

theorem reject (i : ∀ p ∈ Ω, Order.closed 5 p ∈ Ξ) (a : TagReport Ω) :
    D (whereAt Ξ) overflow budget := by
  have h : depth (rejectAt (12 : Fin 17)) ≤ 2^245 := by
    rw [rejectAt,depth_rename]
    exact searchSmall
  exact close (promote (reportAt i a)) h

open DecoderArithmetic in
def exchangeLaws : List (HF.Formula 0) :=
  Values.sep (Unpair.Interchange.point 1 0) ::
  Values.sep (Unpair.LeftProof.addPoint 1 0) ::
  Values.sep (Unpair.LeftProof.point 1 0) ::
  RawSeparate.sepF Iteration.P :: Input.orderSep :: Input.sentences

theorem atExchange (a : TagReport exchangeLaws) :
    D (whereAt (Input.exchangeTheory 5)) overflow budget := by
  refine reject ?_ a
  intro v i
  change Order.closed 5 v ∈ exchangeLaws.map (Order.closed 5)
  exact List.mem_map_of_mem i

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
