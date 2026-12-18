import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderBase
import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementRewrite

/-! # The registered decoder at the current verifier row

The book already contains the region and its closure laws. Following
the right spine of its conjunction charges the first refutation once.
This leaves room for the last projection within the graph interface.
All eleven separation tests are present under the row renaming.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and)
open SetArithmetic (rename)
open Strong (Pf get pad extra fit)
open Recognize (site)
open private Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
variable {n m d : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}

private theorem nextField (h : Pf Γ (andF p q) d) (s : depth (andF p q) ≤ 950) :
    Pf Γ q (max d 5 + 11) ∧ depth q ≤ 950 := by
  rw [depth_and] at s
  refine ⟨?_,by omega⟩
  have k : Deriv (q :: p :: q.imp .bot :: Γ) (q.imp .bot) 0 0 :=
    .hyp (.tail _ (.tail _ List.mem_cons_self))
  have clash := k.mp (Deriv.hyp List.mem_cons_self)
  have b := (extra (q.imp .bot) h).mp clash.impI.impI
  apply b.impI.classical.enlarge
  · simp only [price,depth,Strong.K]
    omega
  · omega

private theorem closedBook {r : Fin 5 → Fin n} (h : Pf Γ (rename r Line.bookF) 0) :
    Pf Γ (rename (fun _ => r 1) Line.closedF) 96 := by
  have b : depth (rename r Line.bookF) ≤ 950 := (depth_rename r _).le.trans Line.book_depth
  unfold Line.bookF at h b
  simp only [Line.rename_and] at h b
  obtain ⟨h₁,b₁⟩ := nextField h b
  obtain ⟨h₂,b₂⟩ := nextField h₁ b₁
  obtain ⟨h₃,b₃⟩ := nextField h₂ b₂
  obtain ⟨h₄,b₄⟩ := nextField h₃ b₃
  obtain ⟨h₅,b₅⟩ := nextField h₄ b₄
  have t := h₅.left (fit (b₅.trans (by decide)))
  rw [Line.rename_comp] at t
  exact pad t (by decide)

private theorem regionOfClosed {u : Fin n} (h : Pf Γ (rename (fun _ => u) Line.closedF) 96) :
    Pf Γ (rename (fun _ => u) Line.regionF) 120 := by
  have b : depth (rename (fun _ => u) Line.closedF) ≤ 950 := by
    rw [depth_rename]
    decide +kernel
  rw [Line.closedF,Line.rename_and] at h b
  exact h.left (fit (b.trans (by decide)))

theorem lookupTests (θ : Fin 1 → Fin 17) : Force.extend θ DecoderLookup.inputs seeded := by
  intro p hp
  obtain ⟨u,i,rfl⟩ := List.mem_map.mp hp
  rw [closedAtInput,Line.rename_comp,show θ ∘ Fin.elim0 = Fin.elim0 from
    funext fun j => j.elim0]
  exact .tail _ (lookupClosed u (by rw [lookupSplit];exact List.mem_append_left _ i))

theorem decoderGround : HistoryAgreement.Graph.Ground seeded (site 2) := by
  have h := closedBook (r:=Atomic.five (site 1) (site 2) (site 3) (site 4) (site 5))
    (atRow (rowOf lookupLaws)).valid
  have w : Pf seeded (rename (fun _ => site 2) Line.closedF) 96 := extra _ h
  exact ⟨⟨lookupBase.eq,regionOfClosed w,fun _ => site 2,lookupTests _⟩,
    lookupBase.facts.data.basis.env,w⟩

theorem decoderLine {i : Fin 17} (ni : Pf seeded (number i) 512) (x : Fin 17) :
    Pf seeded (DecoderLookup.iffF (Children.answer site i x)
      (HistoryAgreement.Graph.formulaView (site 2) (site 3) i x)) 150048 :=
  decoderGround.lineEquation ni (site 3) x

open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem rootNum : Pf seeded (number 10) 512 := by
  have g := Recognize.into (Row.opened (rowOf lookupLaws)) 7 Recognize.fields
  have h := Recognize.carry g (Row.numeric (rowOf lookupLaws)).2
  rw [Line.rename_number] at h
  exact pad (extra _ h) (by decide)

theorem liveAssignment : Pf seeded (.mem 9 (site 2)) 8192 := by
  have g := Recognize.into (Row.opened (rowOf lookupLaws)) 7 Recognize.fields
  have h : Pf seeded (.mem 9 8) 96 :=
    extra _ (Recognize.carry g (Row.details (rowOf lookupLaws)).assigned)
  have key : Pf seeded (.eq 8 (site 2)) 145 :=
    extra _ (Recognize.carry g (Row.header (rowOf lookupLaws)).1)
  have step := Order.AtRank.mem (by decide) lookupBase.eq
    (Order.AtRank.refl (by decide) lookupBase.eq 9) key
  exact pad (Strong.ap step h) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
