import Q5Bounds.Q5.Lower.Frontend.CodeTotalNameBase
import Q5Bounds.Q5.Lower.Frontend.CodePermutationName

/-! # Introducing the two label and name image alternatives -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total

open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Goal done Hit renIn)
open Decide
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M H F x y z v w u a b p q r s : Fin n} {t : Target}
    {P Q : HF.Formula n} {ν α β γ δ ρ : Fin n}

open private success depSuccess isPair from Q5Bounds.Q5.Lower.Frontend.CodePermutationName

def labelImage (F γ r : Fin n) :=
  ex (andF (inLevelF 0 γ.succ) (label F.succ r.succ 0))

theorem labelImageSize (F γ r : Fin n) : depth (labelImage F γ r) ≤ 70 := by
  have h := dep_in (0 : Fin (n+1)) γ.succ
  simp only [labelImage,depth_ex,depth_and,labelDepth]
  omega

theorem renLabel (f : Fin n → Fin m) : rename f (label F r s) = label (f F) (f r) (f s) :=
  rfl

theorem renLabelImage (f : Fin n → Fin m) :
    rename f (labelImage F γ r) = labelImage (f F) (f γ) (f r) := by
  unfold labelImage
  rw [Line.rename_ex,Line.rename_and,renIn,renLabel]
  rfl

theorem labelIntro (l : Pf Γ (inLevelF s γ) 24) (h : Pf Γ (label F r s) d) :
    Pf Γ (labelImage F γ r) (max 24 d+36) := by
  have a : Goal Γ (labelImage F γ r) (max 24 d+36) := by
    refine Goal.witness s (d:=max 24 d+24) ?_
    rw [Line.rename_and,renIn,renLabel]
    exact (done l).leftRight (done h)
  exact a ((labelImageSize ..).trans (by decide))

theorem singletonLabel (u₀ : Pf Γ (doubleton p p r) 0)
    (v₀ : Pf Γ (doubleton q q s) 24) (k : Pf Γ (entry F p q) 24) :
    Pf Γ (label F r s) 112 := by
  have h : Goal Γ (taggedAt F r s) 96 := by
    unfold taggedAt
    refine Goal.witness p (d:=84) ?_
    rw [Line.rename_ex]
    refine Goal.witness q (d:=72) ?_
    exact (done u₀).leftRight ((done v₀).leftRight (done k))
  exact Switch.left (A:=taggedAt F r s) (B:=unchanged (ex (doubleton 0 0 r.succ)) r s)
    (h ((tagAtDepth ..).le.trans (by decide))) ((labelDepth F r s).le.trans (by decide))

theorem nameMatchIntro (o : Pf Γ (ordered u r v) 0) (j : Pf Γ (ordered a s w) 24)
    (k : Pf Γ (entry H u a) 24) (l : Pf Γ (label F r s) 24) :
    Pf Γ (member .name H F v w) 160 := by
  have h : Goal Γ (success H F v w) 144 := by
    unfold success
    refine Goal.witness u (d:=132) ?_
    rw [Line.rename_ex]
    refine Goal.witness r (d:=120) ?_
    rw [Line.rename_ex,Line.rename_ex]
    refine Goal.witness a (d:=108) ?_
    rw [Line.rename_ex,Line.rename_ex,Line.rename_ex]
    refine Goal.witness s (d:=96) ?_
    exact (done o).leftRight ((done j).leftRight ((done k).leftRight (done l)))
  exact Switch.left (A:=success H F v w) (B:=unchanged (isPair v) v w)
    (h ((depSuccess ..).le.trans (by decide))) ((depMember .name H F v w).trans (by decide))

theorem fixedLabel (E : EqEnv Γ) (h : Pf Γ (Force.N (ex (doubleton 0 0 r.succ))) 0) :
    Pf Γ (label F r r) 28 :=
  retainShape (Q:=taggedAt F r r) E r h ((labelDepth F r r).le.trans (by decide))

theorem fixedNonpair (E : EqEnv Γ) (h : Pf Γ (Force.N (isPair v)) 0) :
    Pf Γ (member .name H F v v) 28 :=
  retainShape (Q:=success H F v v) E v h ((depMember .name H F v v).trans (by decide))

theorem byLabel (h : Pf Γ (labelImage F γ r) e) (s : depth Q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (inLevelF y (f γ)) 24 → Pf Δ (label (f F) (f r) y) 24 →
        Pf Δ (rename f Q) d) : Pf Γ Q (max e d+48) := by
  have z : Hit Γ (labelImage F γ r) e := ⟨h,(labelImageSize ..).trans (by decide)⟩
  refine openAt (e:=d) h (z.opened.size.trans (by decide)) (s.trans (by decide)) ?_
  intro Θ i _
  exact go i 0 z.opened.left.pf z.opened.right.pf

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total
end
