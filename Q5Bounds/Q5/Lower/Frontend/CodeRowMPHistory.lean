import Q5Bounds.Q5.Lower.Frontend.CodeRowMPNode

/-! # Opening the actual satisfaction formula and restricting its histories -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q r : HF.Formula n} {U D g h a b c i j x s : Fin n}

open DecoderLookup (iffF iffDepth entryDepth)
open Q5Bounds.Choice.SetForcing

def fixedStep : HF.Formula 5 :=
  (decoder.recursion (fun _ _ : Unit => False)).formula 0 1 2 3 4

def step (U D g i x : Fin n) := rename (Atomic.five U D g i x) fixedStep

def point (U D g i : Fin n) : HF.Formula n :=
  .all (iffF (entry g.succ i.succ 0) (step U.succ D.succ g.succ i.succ 0))

def hist (U D g i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (point U.succ D.succ g.succ 0))

def sat (U D i x : Fin n) :=
  ex (andF (hist U.succ D.succ 0 i.succ) (step U.succ D.succ 0 i.succ x.succ))

theorem stepMap (f : Fin n → Fin m) (U D g i x : Fin n) :
    rename f (step U D g i x) = step (f U) (f D) (f g) (f i) (f x) := by
  rw [step,Line.rename_comp,Atomic.mapFive]
  rfl

theorem pointMap (f : Fin n → Fin m) (U D g i : Fin n) :
    rename f (point U D g i) = point (f U) (f D) (f g) (f i) := by
  simp only [point,iffF,Line.rename_and,rename,Order.renameEntry,stepMap]
  rfl

theorem histMap (f : Fin n → Fin m) (U D g i : Fin n) :
    rename f (hist U D g i) = hist (f U) (f D) (f g) (f i) := by
  rw [hist,rename,rename,rename,pointMap]
  rfl

theorem satMap (f : Fin n → Fin m) (U D i x : Fin n) :
    rename f (sat U D i x) = sat (f U) (f D) (f i) (f x) := by
  rw [sat,Line.rename_ex,Line.rename_and,histMap,stepMap]
  rfl

open private Decoder.test from Q5Bounds.Q5.Lower.Frontend.SatisfactionLogic
open private Line.rename_or from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem stepEq (U D g i x : Fin n) : step U D g i x = Decoder.test decoder U D g i x := by
  change rename (Atomic.five U D g i x) (Decoder.test decoder 0 1 2 3 4) = _
  simp only [Decoder.test,Line.rename_and,Line.rename_ex,Line.rename_or,rename,Order.renameEntry,
    Order.renameOrdered,Line.rename_comp,SetArithmetic.two_map,SetArithmetic.three_map,Decoder.four_map]
  rfl

private theorem canonical : Line.satF = sat 0 1 2 3 := by
  simp only [sat,hist,point,stepEq]
  rfl

theorem satAt (U D i x : Fin n) : rename (Decoder.four U D i x) Line.satF = sat U D i x := by
  rw [canonical,satMap]
  rfl

theorem stepDepth (U D g i x : Fin n) : depth (step U D g i x) = 177 := by
  rw [step,depth_rename]
  decide +kernel

theorem pointDepth (U D g i : Fin n) : depth (point U D g i) = 182 := by
  rw [point,depth,iffDepth,stepDepth,entryDepth]
  decide

theorem histDepth (U D g i : Fin n) : depth (hist U D g i) = 184 := by
  rw [hist,depth,depth,pointDepth,depth]
  decide

theorem satDepth (U D i x : Fin n) : depth (sat U D i x) = 189 := by
  rw [sat,depth_ex,depth_and,histDepth,stepDepth]
  decide

theorem atPoint (v : Pf Γ (hist U D g i) d) (l : Pf Γ (.mem j i) e) :
    Pf Γ (point U D g j) (max (d+2) e + 1) := by
  have z : price (hist U D g i) ≤ K := fit ((histDepth ..).le.trans (by decide))
  have t := (v.allE j).enlarge (max_le le_rfl z) le_rfl
  rw [rename,rename,pointMap] at t
  exact ap t l

theorem atEntry (v : Pf Γ (point U D g i) d) (x : Fin n) :
    Pf Γ (iffF (entry g i x) (step U D g i x)) (d+2) := by
  have t := (v.allE x).enlarge (max_le le_rfl
    (fit ((pointDepth U D g i).le.trans (by decide)))) le_rfl
  simp only [iffF,Line.rename_and,rename,Order.renameEntry,stepMap] at t
  exact t

theorem read (v : Pf Γ (point U D g i) d) (l : Pf Γ (entry g i x) e) :
    Pf Γ (step U D g i x) (max (d+26) e + 1) := by
  have t := atEntry v x
  have z : price (iffF (entry g i x) (step U D g i x)) ≤ K :=
    fit (by rw [iffDepth,entryDepth,stepDepth]; decide)
  exact ap (t.left z) l

theorem write (v : Pf Γ (point U D g i) d) (l : Pf Γ (step U D g i x) e) :
    Pf Γ (entry g i x) (max (d+26) e + 1) := by
  have t := atEntry v x
  have z : price (iffF (entry g i x) (step U D g i x)) ≤ K :=
    fit (by rw [iffDepth,entryDepth,stepDepth]; decide)
  exact ap (t.right z) l

theorem emit (v : Pf Γ (hist U D g i) d) (l : Pf Γ (step U D g i x) e) :
    Pf Γ (sat U D i x) (max d e+36) := by
  apply Deriv.exI g _ (fit ((satDepth ..).le.trans (by decide)))
  rw [Line.rename_and,histMap,stepMap]
  exact v.andI l (fit (by rw [depth_and,histDepth,stepDepth]; decide))

theorem obtainStep (t : Pf Γ (sat U D i x) d) (sm : depth q ≤ 1000)
    (run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {g : Fin m}, Pf Δ (hist (f U) (f D) g (f i)) 24 →
        Pf Δ (step (f U) (f D) g (f i) (f x)) 24 → Pf Δ (rename f q) e) :
    Pf Γ q (max d e+48) := by
  let w := andF (hist U.succ D.succ 0 i.succ) (step U.succ D.succ 0 i.succ x.succ)
  have p : Pf (w :: Γ.map (rename Fin.succ)) w 0 := get List.mem_cons_self
  have r : price w ≤ K := fit (by unfold w; rw [depth_and,histDepth,stepDepth]; decide)
  exact t.exE (run (bind Γ w) (p.left r) (p.right r))
    (room ((satDepth ..).le.trans (by decide))) (room (by omega))

end Q5Bounds.Frontend.SetProof.Row.MP
end
