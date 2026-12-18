import Q5Bounds.Q5.Lower.Frontend.CodeSiteSeedBase
import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementStage

/-! # Fields available to the theory branch before the book is complete -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Row.MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test.Definable (pairAt reach head)
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)
open Strong (Pf pad carry ap get)
open HistoryAgreement (background)
open HistoryAgreement.Graph (Ground)
open private Line.rename_comp Line.rename_number Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Prepared.Field Prepared.Field.left Prepared.Field.right Prepared.Field.pf
  Prepared.field Prepared.numbersAt Prepared.tablesSize
  from Q5Bounds.Q5.Lower.Frontend.CodePreparedInside
open private HistoryAgreement.inputsToHistory
  from Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementPrepared
open private Children.headerPrice Children.identify
  from Q5Bounds.Q5.Lower.Frontend.CodeRowOpen
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {s : Fin 6 → Fin n} {g : Fin n → Fin m} {G : HF.Formula 1}

structure Book (Γ : List (HF.Formula n)) (G : HF.Formula 1) (s : Fin 6 → Fin n) : Prop where
  basis : Base Γ
  ground : Ground Γ (s 2)
  num : Pf Γ (number (s 1)) 24
  no : Pf Γ ((Row.Recognize.rejectAt (s 1)).imp .bot) 24
  root : Pf Γ (number (s 5)) 24
  request : Pf Γ (pairAt Line.requestRoot (s 1) (s 5)) 144
  header : Pf Γ (rename (three (s 2) (s 3) (s 5)) Line.headerF) 48
  terms : Pf Γ (rename (two (s 2) (s 4)) Line.termsF) 72
  diagram : Pf Γ (rename (three (s 2) (s 3) (s 4)) Line.diagramF) 96
  rank : Pf Γ (rename (fun _ => s 2) G) 24

theorem Book.map (a : Book Γ G s) (k : Force.extend g Γ Δ) : Book Δ G (g ∘ s) := by
  have nx := carry k a.num
  have nr := carry k a.root
  have req := carry k a.request
  have no := carry k a.no
  have hd := carry k a.header
  have te := carry k a.terms
  have di := carry k a.diagram
  have gr := carry k a.rank
  rw [Line.rename_number] at nx nr
  rw [Children.renamePairAt] at req
  rw [Row.Recognize.rejectAt,rename,Line.rename_comp,rename] at no
  rw [Line.rename_comp,SetArithmetic.three_map] at hd di
  rw [Line.rename_comp,SetArithmetic.two_map] at te
  rw [Line.rename_comp] at gr
  exact ⟨a.basis.map k,a.ground.map k,nx,no,nr,req,hd,te,di,gr⟩

theorem book {Ω : List (HF.Formula 1)} (inc : ∀ u ∈ Parse.extras, u ∈ Ω)
    (small : depth G ≤ 2^245) : Book (history (background Ω) G) G slots := by
  let Λ := background Ω
  have h := Prepared.numbersAt Λ G
  simp only [parsed,Line.rename_and,Line.rename_number,Children.renamePairAt] at h
  have b := Prepared.field (Γ:=history Λ G) (Prepared.tablesSize small) List.mem_cons_self
  unfold tables records at b
  have c : Pf (history Λ G)
      (rename (shiftSlots 4 3) (rename (shiftSlots 1 3) Line.acceptable)) 0 :=
    get (.tail _ (.tail _ List.mem_cons_self))
  rw [Line.rename_comp,show shiftSlots 4 3 ∘ shiftSlots 1 3 = (fun _ => 6)
    from funext (Fin.cases rfl fun i => i.elim0)] at c
  have p : price (rename (fun _ => (6 : Fin 7)) Line.acceptable) ≤ Strong.K := by
    have := Line.acceptable_depth245
    rw [price,depth_rename,Strong.K]
    omega
  rw [Line.acceptable,Line.rename_and] at p c
  have nx := c.left p
  rw [Line.rename_number] at nx
  have a := (Parse.basis inc).1.map (HistoryAgreement.inputsToHistory Λ G)
  exact ⟨a, HistoryAgreement.Graph.ground Ω small, nx, c.right p, Prepared.Field.pf (Prepared.Field.left h),
    Prepared.Field.pf (Prepared.Field.left (Prepared.Field.right (Prepared.Field.right (Prepared.Field.right (Prepared.Field.right (Prepared.Field.right h)))))), Prepared.Field.pf (Prepared.Field.left (Prepared.Field.left b)), Prepared.Field.pf (Prepared.Field.left (Prepared.Field.right (Prepared.Field.left b))),
    Prepared.Field.pf (Prepared.Field.left (Prepared.Field.right (Prepared.Field.right (Prepared.Field.left b)))), Prepared.Field.pf (Prepared.Field.right b)⟩

theorem Book.identify {i y σ u v : Fin n} (a : Book Γ G s)
    (w : Children.Details Γ s i y σ u v 96) :
    Pf Γ (.eq u (s 2)) 145 ∧ Pf Γ (.eq v (s 5)) 145 := by
  have z : depth Line.headerF ≤ 900 := by decide +kernel
  have h := pad (e:=72) a.header (by decide)
  unfold Line.headerF at h z
  obtain ⟨r,t,l⟩ := Children.headerPrice z
  have y := (h.specialise u r).specialise v t
  have dep {z : HF.Formula 5} {ρ : Fin 5 → Fin n}
      (_ : Pf Γ (rename ρ z) 76) (low : depth z ≤ 900) : depth (rename ρ z) ≤ 900 :=
    (depth_rename ρ z).le.trans low
  exact Children.identify y (dep y l) w.table w.key

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
