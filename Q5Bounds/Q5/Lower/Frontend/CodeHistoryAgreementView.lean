import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementAccess

/-! # Guarded substitution of the readings for all recursive children -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong
open GuardRewrite (Bi lift)
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderLookup (iffF iffDepth numberDepth entryDepth histF stepF matchesF child onlyF readF)
open Source.Forcing (Decoder)
open Source.Forcing.Arithmetic.Test (decoder)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {σ : Fin 4 → Fin n} {P : HF.Formula 6}
    {g f a b c x y i j U L s D : Fin n}

def termView (L U s i x : Fin n) :=
  andF (.mem x U) (orF (ex (andF (rename (two i.succ 0) child) (readF L.succ U.succ s.succ 0 x.succ)))
    (andF (.imp (ex (rename (two i.succ 0) child)) .bot) (orF (onlyF L U s i x)
      (andF (empty x) (.imp (ex (onlyF L.succ U.succ s.succ i.succ 0)) .bot)))))

/-- The internal decoder uses recursive readings, including under both stack binders. -/
def formulaView (u d a x : Fin n) : HF.Formula n :=
  andF (.mem x u)
      (orF (andF (rename (two d a) decoder.atomic) (rename (Decoder.four u d a x) decoder.value))
      (orF (ex (andF (andF (.mem 0 a.succ) (rename (three d.succ a.succ 0) decoder.neg))
        (.imp (Row.MP.sat u.succ d.succ 0 x.succ) .bot)))
      (orF (ex (ex (andF (andF (.mem 1 a.succ.succ) (andF (.mem 0 a.succ.succ)
        (rename (Decoder.four d.succ.succ a.succ.succ 1 0) decoder.and)))
        (andF (Row.MP.sat u.succ.succ d.succ.succ 1 x.succ.succ) (Row.MP.sat u.succ.succ d.succ.succ 0 x.succ.succ)))))
      (orF (ex (ex (andF (andF (.mem 1 a.succ.succ) (andF (.mem 0 a.succ.succ)
        (rename (Decoder.four d.succ.succ a.succ.succ 1 0) decoder.or)))
        (orF (Row.MP.sat u.succ.succ d.succ.succ 1 x.succ.succ) (Row.MP.sat u.succ.succ d.succ.succ 0 x.succ.succ)))))
      (orF (ex (ex (andF (andF (.mem 1 a.succ.succ) (andF (.mem 0 a.succ.succ)
        (rename (Decoder.four d.succ.succ a.succ.succ 1 0) decoder.imp)))
        (.imp (Row.MP.sat u.succ.succ d.succ.succ 1 x.succ.succ) (Row.MP.sat u.succ.succ d.succ.succ 0 x.succ.succ)))))
      (orF (ex (ex (andF (andF (.mem 1 a.succ.succ) (andF (.mem 0 a.succ.succ)
        (rename (Decoder.four d.succ.succ a.succ.succ 1 0) decoder.iff)))
        (andF (.imp (Row.MP.sat u.succ.succ d.succ.succ 1 x.succ.succ) (Row.MP.sat u.succ.succ d.succ.succ 0 x.succ.succ)) (.imp (Row.MP.sat u.succ.succ d.succ.succ 0 x.succ.succ) (Row.MP.sat u.succ.succ d.succ.succ 1 x.succ.succ))))))
      (orF (ex (andF (andF (.mem 0 a.succ) (rename (three d.succ a.succ 0) decoder.all))
        (.all (.imp (.mem 0 u.succ.succ) (.all (.imp (VonNeumannArithmetic.ordered 1 x.succ.succ.succ 0) (Row.MP.sat u.succ.succ.succ d.succ.succ.succ 2 0)))))))
      (ex (andF (andF (.mem 0 a.succ) (rename (three d.succ a.succ 0) decoder.some))
        (ex (andF (.mem 0 u.succ.succ) (ex (andF (VonNeumannArithmetic.ordered 1 x.succ.succ.succ 0) (Row.MP.sat u.succ.succ.succ d.succ.succ.succ 2 0))))))))))))))

theorem renameRead (ρ : Fin n → Fin m) (L U s i x : Fin n) :
    rename ρ (readF L U s i x) = readF (ρ L) (ρ U) (ρ s) (ρ i) (ρ x) := by
  rw [readF,Line.rename_ex,Line.rename_and,termHistoryMap,renameTerm]
  rfl

theorem termViewMap (ρ : Fin n → Fin m) (L U s i x : Fin n) :
    rename ρ (termView L U s i x) = termView (ρ L) (ρ U) (ρ s) (ρ i) (ρ x) := by
  simp only [termView,Line.rename_and,Line.rename_ex,Line.rename_or,rename,Line.rename_comp,
    SetArithmetic.two_map,renameRead]
  rfl

theorem formulaViewMap (ρ : Fin n → Fin m) (U D i x : Fin n) :
    rename ρ (formulaView U D i x) = formulaView (ρ U) (ρ D) (ρ i) (ρ x) := by
  simp only [formulaView,Line.rename_and,Line.rename_ex,Line.rename_or,rename,Line.rename_comp,
    SetArithmetic.two_map,SetArithmetic.three_map,Decoder.four_map,Row.MP.satMap,
    Order.renameOrdered]
  rfl

theorem termViewDepth (L U s i x : Fin n) : depth (termView L U s i x) ≤ 500 := by
  have e : depth (empty x) = 2 := rfl
  simp only [termView,depth_and,DecoderLookup.orDepth,depth_ex,depth_rename,
    DecoderLookup.childDepth,DecoderLookup.onlyDepth,DecoderLookup.readDepth,e,depth]
  decide

theorem formulaViewDepth (U D i x : Fin n) : depth (formulaView U D i x) ≤ 500 := by
  simp only [formulaView,depth_and,DecoderLookup.orDepth,depth_ex,Row.MP.satDepth,depth_rename,
    DecoderLookup.orderedDepth,depth]
  decide +kernel

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
