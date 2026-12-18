import Q5Bounds.Q5.Lower.Frontend.CodePermutationChoice
import Q5Bounds.Q5.Lower.Frontend.CodePermutationParts

/-! # The action on singleton and nonsingleton labels -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

abbrev tagged (F d b p q : Fin n) :=
  andF (doubleton p p d) (andF (doubleton q q b) (entry F p q))
abbrev taggedAt (F d b : Fin n) :=
  ex (ex (tagged F.succ.succ d.succ.succ b.succ.succ 1 0))

theorem tagDepth (F d b p q : Fin n) : depth (tagged F d b p q) = 30 := by
  simp only [tagged,depth_and,doubleDepth,entryDepth]; rfl

theorem tagAtDepth (F d b : Fin n) : depth (taggedAt F d b) = 36 := by
  simp only [taggedAt,depth_ex,tagDepth]

theorem labelDepth (F d b : Fin n) : depth (label F d b) = 38 := by
  change depth (orF (taggedAt F d b) (unchanged (ex (doubleton 0 0 d.succ)) d b)) = 38
  simp only [Switch.orDepth,unchanged,depth_and,depth,depth_ex,doubleDepth]; rfl

theorem entryChange (E : EqEnv Γ) (same : Pf Γ (.eq p q) d)
    (a : Pf Γ (entry T p y) 512) : Pf Γ (entry T q y) (max d 512 + 12200) :=
  changeFirst E (entry (1 : Fin 3) 0 2) (by decide) (two T y) same a

theorem seenTag (a : Pf Γ (taggedAt T x y) 0) :
    Pf Γ (ex (doubleton 0 0 x.succ)) 1024 := by
  refine pad (openPair (Q:=ex (doubleton 0 0 x.succ)) a (by rw [tagDepth];decide)
    (of_decide_eq_true rfl) (e:=36) ?_) (by decide)
  intro Δ i p
  rw [Line.rename_ex]
  apply Deriv.exI 1 (d:=24) _ (by rw [price,depth_ex,depth_rename,doubleDepth]; decide)
  have r : price (tagged T.succ.succ x.succ.succ y.succ.succ 1 0) ≤ K := by
    rw [price,tagDepth]; decide
  exact p.left r

theorem labelAgree {p' q' : Fin n} (E : EqEnv Γ) (ext : Ext Γ)
    (D : Determines Γ .name T)
    (l : Pf Γ (tagged T x y p q) 0) (r : Pf Γ (tagged T x z p' q') 0) :
    Pf Γ (.eq y z) (2^200+30000) := by
  have pl : price (tagged T x y p q) ≤ K := by rw [price,tagDepth]; decide
  have pr : price (tagged T x z p' q') ≤ K := by rw [price,tagDepth]; decide
  have l' := l.right pl
  have r' := r.right pr
  have lp := E.leftMem (pad (l.left pl) (by decide))
  have eq := Order.singletonOut (pad (r.left pr) (by decide)) lp
  have a := entryChange E eq (T:=T) (y:=q) (pad (l'.right (of_decide_eq_true rfl)) (by decide))
  have b : Pf (entry T p' q :: Γ) (.eq q q') (2^200) :=
    D (plusHyp Γ (entry T p' q)) (p:=p') (j:=q) (k:=q') (get List.mem_cons_self)
      (extra _ (pad (r'.right (of_decide_eq_true rfl)) (by decide)))
  have c := cite (Q:=.eq q q') a (by rw [entryDepth]; decide) (of_decide_eq_true rfl) b
  exact pad (doubles E ext (l'.left (of_decide_eq_true rfl)) (r'.left (of_decide_eq_true rfl))
    c c) (by decide)

theorem labels (E : EqEnv Γ) (ext : Ext Γ) (D : Determines Γ .name T)
    (u : Pf Γ (label T x y) 24) (v : Pf Γ (label T x z) 24) :
    Pf Γ (.eq y z) (2^201) := by
  let P := taggedAt T x y
  let Q := taggedAt T x z
  apply pad (branch E (P:=P) (Q:=Q) (R:=ex (doubleton 0 0 x.succ)) (x:=x) (d:=2^200+30400)
    (by unfold P; rw [tagAtDepth]; decide) (by unfold Q;rw [tagAtDepth]; decide) (of_decide_eq_true rfl) u v
    (seenTag (T:=T) (y:=y) (get List.mem_cons_self)) (seenTag (T:=T) (y:=z) (get List.mem_cons_self)) ?_) (by decide)
  let Δ := Q :: P :: Γ
  have i := comp (plusHyp Γ P) (plusHyp (P :: Γ) Q)
  have a : Pf Δ P 0 := get (.tail _ List.mem_cons_self)
  have b : Pf Δ Q 0 := get List.mem_cons_self
  refine pad (openPair (Q:=.eq y z) a (e:=2^200+30200) (by rw [tagDepth]; decide)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ j l
  have b' : Pf Θ (taggedAt T.succ.succ x.succ.succ z.succ.succ) 0 := carry j b
  refine pad (openPair (Q:=.eq y.succ.succ z.succ.succ) b' (e:=2^200+30000)
    (by rw [tagDepth]; decide) (of_decide_eq_true rfl) ?_) (by decide)
  intro Ξ k r
  have m := comp i (comp j k)
  exact labelAgree (y:=up4 y) (z:=up4 z) (E.map m) (ext.map m) (D.map m)
    (p:=3) (q:=2) (p':=1) (q':=0) (x:=up4 x) (carry k l) r

theorem matchEntry {x' : Fin n} (E : EqEnv Γ) (l : Pf Γ (uniqueAt G x) 4096)
    (a : Pf Γ (entry G x y) 512) (b : Pf Γ (entry G x' z) 512)
    (eq : Pf Γ (.eq x x') 4096) : Pf Γ (.eq y z) 20000 := by
  have c := entryChange E (E.symm eq) b
  exact pad (uniqueUse l (pad a (by decide)) c) (by decide)
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
