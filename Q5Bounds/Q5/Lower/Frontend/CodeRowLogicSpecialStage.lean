import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOther

/-! # Prefix bits of a congruence table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}
variable {H N c : Fin n}
open private Line.rename_prod from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

def Mark (H i r : Fin n) := andF (.mem i r) (.mem i H)

def Bit (D H i r v : Fin n) :=
  andF ((Div D v).imp (Mark H i r)) ((Mark H i r).imp (Div D v))

def Entry (M H r v i s z D : Fin n) :=
  (successor i s).imp ((prodF M s z).imp ((successor z D).imp (Bit D H i r v)))

def Stage (l M H r v : Fin n) :=
  HF.Formula.all (.imp (number 0) (.imp (.mem 0 l.succ)
    (.all (.all (.all (Entry M.succ.succ.succ.succ H.succ.succ.succ.succ r.succ.succ.succ.succ
      v.succ.succ.succ.succ 3 2 1 0))))))

def product (l M H r : Fin n) :=
  ex (andF (number 0) (Stage l.succ M.succ H.succ r.succ 0))

def productTest : HF.Formula 5 := product 1 2 3 0

theorem Mark.map (f : Fin n → Fin m) :
    rename f (Mark H i r) = Mark (f H) (f i) (f r) := by
  rw [Mark,Line.rename_and]
  rfl

theorem Bit.map (f : Fin n → Fin m) :
    rename f (Bit D H i r v) = Bit (f D) (f H) (f i) (f r) (f v) := by
  simp only [Bit,Line.rename_and,rename,Mark.map,divRename]

theorem Entry.map (f : Fin n → Fin m) :
    rename f (Entry M H r v i s z D) =
      Entry (f M) (f H) (f r) (f v) (f i) (f s) (f z) (f D) := by
  simp only [Entry,rename,Line.rename_prod,Bit.map]
  rfl

theorem Stage.map (f : Fin n → Fin m) :
    rename f (Stage l M H r v) = Stage (f l) (f M) (f H) (f r) (f v) := by
  simp only [Stage,rename,Line.rename_number,Entry.map]
  rfl

theorem product.map (f : Fin n → Fin m) :
    rename f (product l M H r) = product (f l) (f M) (f H) (f r) := by
  rw [product,Line.rename_ex,Line.rename_and,Line.rename_number,Stage.map]
  rfl

theorem Bit.size (D H i r v : Fin n) : depth (Bit D H i r v) ≤ 170 := by
  simp only [Bit,depth_and,depth,Mark,MP.Witness.Reach.Pure.Div,depth_ex,AddAdvance.numDepth,Unpair.prodDepth]
  decide

theorem Entry.size (M H r v i s z D : Fin n) : depth (Entry M H r v i s z D) ≤ 180 := by
  have := Bit.size D H i r v
  simp only [Entry,depth,AddAdvance.succDepth,Unpair.prodDepth]
  omega

theorem Stage.size (l M H r v : Fin n) : depth (Stage l M H r v) ≤ 200 := by
  have := Entry.size M.succ.succ.succ.succ H.succ.succ.succ.succ r.succ.succ.succ.succ
    v.succ.succ.succ.succ 3 2 1 0
  simp only [Stage,depth,AddAdvance.numDepth]
  omega

theorem product.size (l M H r : Fin n) : depth (product l M H r) ≤ 210 := by
  have := Stage.size l.succ M.succ H.succ r.succ 0
  rw [product,depth_ex,depth_and,AddAdvance.numDepth]
  omega

theorem productDepth : depth productTest ≤ 210 := product.size ..

theorem product.intro (nv : Pf Γ (number v) 512) (h : Pf Γ (Stage l M H r v) d) :
    Pf Γ (product l M H r) (max 512 d+36) := by
  have t : Build Γ (product l M H r) AddSeed.K (max 512 d + 36) := by
    unfold product
    apply Build.one (d:=max 512 d + 24) v
    rw [Line.rename_and,Line.rename_number,Stage.map]
    exact (done nv).and (done h)
  exact t (fit ((product.size ..).trans (by decide)))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
