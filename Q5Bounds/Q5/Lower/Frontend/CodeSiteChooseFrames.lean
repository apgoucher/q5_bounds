import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseHistory

/-! # Regular levels and a single history for all four mixes

The table is constructed only once at the highest regular level.
Every lower level uses the restriction of that very same history. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

structure Stage (Γ : List (HF.Formula n)) (g b V : Fin n) : Prop where
  ground : Ground Γ
  regular : Pf Γ (regularF b) 0
  layer : Pf Γ (level b V) 0
  history : Pf Γ (Order.history g b) 0

theorem Stage.frame (s : Stage Γ g b V) : CheckRank.Frame Γ b V :=
  ⟨s.ground,pad s.regular (by decide),pad s.layer (by decide)⟩

theorem Stage.map {j : Fin n → Fin m} (s : Stage Γ g b V)
    (i : Force.extend j Γ Δ) : Stage Δ (j g) (j b) (j V) := by
  have a := carry i s.regular
  have l := carry i s.layer
  have p := carry i s.history
  rw [renReg] at a
  rw [renLevel] at l
  rw [renameHistory] at p
  exact ⟨s.ground.map i,a,l,p⟩

theorem withTop (pair : pairLaw n ∈ Γ) (a : Ready Γ HistoryTable.rules)
    (k : Ground Γ) (r : Pf Γ (regularF b) 512)
    (lev : Hit Γ (ex (level b.succ 0)) 1024) (sz : depth Q ≤ 430)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
      Force.extend j Γ Δ → ∀ g V, Stage Δ g (j b) V → Pf Δ (rename j Q) d) :
    Pf Γ Q (d+2^227) := by
  let P := level b.succ 0
  let R := regularF b.succ
  let H := Order.history 0 b.succ.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  let i := added P Γ
  let j := Joint.push Δ R
  let f := Force.comp i j
  have u : Stage (H :: (R :: Δ).map (rename Fin.succ)) 0 b.succ.succ 1 := by
    let l := added H (R :: Δ)
    have p := carry l (Order.extra R lev.opened.pf)
    have s := carry l (get (u:=R) (d:=0) List.mem_cons_self)
    rw [show R = regularF b.succ from rfl, renReg] at s
    rw [renLevel] at p
    exact ⟨(k.map f).map l,s,p,get List.mem_cons_self⟩
  have j₀ : CheckRank.Frame (R :: Δ) b.succ 0 :=
    ⟨k.map f,get List.mem_cons_self,Order.extra R (pad lev.opened.pf (by decide))⟩
  have h := HistoryTable.existsHistory (f _ pair) j₀ (a.map f)
  have h' : Hit (R :: Δ) (ex H) (2^226) :=
    ⟨h,by have s := histDepth (0 : Fin (n+2)) b.succ.succ
          rw [depth_ex]; unfold H; omega⟩
  have v := use (Force.comp f (added H (R :: Δ))) 0 1 u
  have z := carry i r
  rw [renReg] at z
  refine pad (lev.elim (p:=Q) (e:=512+(max (2^226) d+48)) ?_ sz) (by omega)
  intro sm
  refine Deriv.inlineProof (v:=R) ?_ z
  refine h'.elim (e:=d) ?_ sm
  rw [Line.rename_comp]
  exact done v

theorem Stage.lower (stage : Stage Γ g b V)
    (r : Pf Γ (regularF η) 512) (lt : Pf Γ (.mem η b) 566)
    (sz : depth Q ≤ 430)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
      Force.extend j Γ Δ → ∀ U, Stage Δ (j g) (j η) U → Pf Δ (.mem (j η) (j b)) 0 →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+4000) := by
  let P := level η.succ 0
  let R := regularF η.succ
  let L := HF.Formula.mem η.succ b.succ
  let A := Order.history g.succ η.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  let i := added P Γ
  let j := Force.comp (Joint.push Δ R) (Joint.push _ L)
  let f := Force.comp i j
  let v := Joint.push (L :: R :: Δ) A
  have sp := stage.map f
  have l : Pf (L :: R :: Δ) L 0 := get List.mem_cons_self
  have h := historyCut (t:=η.succ) (pad sp.regular (by decide)) l (pad sp.history (by decide))
  have u : Stage (A :: L :: R :: Δ) g.succ η.succ 0 :=
    ⟨sp.ground.push A,get (.tail _ (.tail _ List.mem_cons_self)),
      get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),get List.mem_cons_self⟩
  have final := use (Force.comp f v) 0 u (Order.extra A l)
  have s := carry i r
  rw [renReg] at s
  have b₀ := ((final.inlineProof h).inlineProof (Order.extra R (carry i lt))).inlineProof s
  have lev : Hit Γ (ex P) (max 0 566+224) :=
    ⟨levelBelow stage.layer lt, by have z := levelDepth η.succ 0; rw [depth_ex]; unfold P; omega⟩
  exact pad (lev.elim (p:=Q) (done b₀) sz) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
