import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementNumbers
import Q5Bounds.Q5.Lower.Frontend.CodeGuardRewrite

/-! # Local progress for agreement at a common cut

A history body has two extra slots, the output followed by the index.
The proof under each assignment may consult the old prefix for any
smaller index and any output, even under further binders. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong
open private Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {g f a b c x y i j U : Fin n}

open GuardRewrite (Bi lift)
open DecoderLookup (iffF)
open Source.Forcing (Decoder)
variable {P Q : HF.Formula (n+2)}

def slots (g f i : Fin n) : Fin 4 → Fin n := Decoder.four g f i i

def atPoint (g f b : Fin n) : HF.Formula n :=
  .all (iffF (entry g.succ b.succ 0) (entry f.succ b.succ 0))

def prior (g f i b : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 b.succ) (.imp (.mem 0 i.succ) (atPoint g.succ f.succ 0)))

def Previous (Γ : List (HF.Formula n)) (g f b : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m},
    Force.extend ρ Γ Δ → ∀ {c : Fin m}, Pf Δ (.mem c (ρ b)) 512 →
      ∀ z : Fin m, Bi Δ (entry (ρ g) c z) (entry (ρ f) c z) K 8192

theorem Previous.map (h : Previous Γ g f b) (v : Force.extend ρ Γ Δ) :
    Previous Δ (ρ g) (ρ f) (ρ b) := fun k => h (Force.comp v k)

theorem Previous.fresh (h : Previous Γ g f b) :
    Previous (lift Γ) g.succ f.succ b.succ :=
  h.map (ρ:=Fin.succ) fun _ k => List.mem_map_of_mem k

theorem Previous.push (h : Previous Γ g f b) (p : HF.Formula n) :
    Previous (p :: Γ) g f b := h.map (Force.addContext Γ p)

theorem atPointDepth (g f c : Fin n) : depth (atPoint g f c) = 29 := by
  rw [atPoint,depth,DecoderLookup.iffDepth,DecoderLookup.entryDepth,DecoderLookup.entryDepth]
  rfl

theorem fromPoint (t : Pf Γ (atPoint g f c) 641) (x : Fin n) :
    Bi Γ (entry g c x) (entry f c x) K 8192 := by
  have e : Pf Γ (iffF (entry g c x) (entry f c x)) 643 :=
    (t.allE x).enlarge (max_le le_rfl (fit (p:=atPoint g f c) (by rw [atPointDepth]; decide))) le_rfl
  have h : price (iffF (entry g c x) (entry f c x)) ≤ K :=
    fit (by rw [DecoderLookup.iffDepth,DecoderLookup.entryDepth,DecoderLookup.entryDepth]; decide)
  exact Bi.ofProofs (pad (e.left h) (by decide)) (pad (e.right h) (by decide))

private theorem previous (v : Pf Γ (good i) 0) (t : Pf Γ (.mem b i) 0)
    (z : Pf Γ (prior g f i b) 51) : Previous Γ g f b := by
  intro m Δ ρ ext c l x
  have u : Pf Δ (good (ρ i)) 0 := carry ext v
  have q : Pf Δ (.mem (ρ b) (ρ i)) 0 := carry ext t
  have ci := descend u q l
  have h : Pf Δ (prior (ρ g) (ρ f) (ρ i) (ρ b)) 51 := carry ext z
  have r : Pf Δ ((HF.Formula.mem c (ρ b)).imp
      ((HF.Formula.mem c (ρ i)).imp (atPoint (ρ g) (ρ f) c))) 53 :=
    (h.allE c).enlarge (max_le le_rfl
      (fit (by simp only [depth,atPointDepth]; decide))) le_rfl
  exact fromPoint (ap (ap r l) ci) x

def history (g i : Fin n) (P : HF.Formula (n+2)) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (.all (iffF (entry g.succ.succ 1 0) P)))

def Local (g f : Fin n) (P Q : HF.Formula (n+2)) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} (ρ : Fin n → Fin m) (b y : Fin m),
    Previous Δ (ρ g) (ρ f) b →
    Bi Δ (rename (Fin.cases y (Fin.cases b ρ)) P)
      (rename (Fin.cases y (Fin.cases b ρ)) Q) K 16384

private theorem read (v : Pf Γ (history g i P) d) (sm : depth P ≤ 500)
    (ext : Force.extend ρ Γ Δ) (j x : Fin m) (l : Pf Δ (.mem j (ρ i)) 0) :
    Pf Δ (iffF (entry (ρ g) j x) (rename (Fin.cases x (Fin.cases j ρ)) P)) (d+5) := by
  have a := (carry ext v).specialise j
    (fit (by simp only [depth,DecoderLookup.iffDepth,DecoderLookup.entryDepth]; omega))
  rw [rename,rename] at a
  have y := (ap a l).specialise x
    (fit (by simp only [depth,DecoderLookup.iffDepth,DecoderLookup.entryDepth]; omega))
  exact y

private theorem combine {A B : HF.Formula n}
    (g : Pf Γ (iffF p A) d) (f : Pf Γ (iffF q B) d)
    (t : Bi Γ A B K 16384)
    (sp : depth p ≤ 100) (sq : depth q ≤ 100) (sa : depth A ≤ 500) (sb : depth B ≤ 500) :
    Pf Γ (iffF p q) (d+16450) := by
  have gr := fit (p:=iffF p A) (by rw [DecoderLookup.iffDepth]; omega)
  have fr := fit (p:=iffF q B) (by rw [DecoderLookup.iffDepth]; omega)
  have v : Pf Γ (.imp p q) (d+16420) := by
    have u := ap (extra p (g.left gr)) (get (d:=0) List.mem_cons_self)
    have b := (t.push p).use u (fit (by rw [depth]; omega))
    apply (ap (extra p (f.right fr)) b).impI.enlarge
    · exact max_le le_rfl (fit (by rw [depth]; omega))
    · omega
  have w : Pf Γ (.imp q p) (d+16420) := by
    have u := ap (extra q (f.left fr)) (get (d:=0) List.mem_cons_self)
    have a := (t.symm.push q).use u (fit (by rw [depth]; omega))
    apply (ap (extra q (g.right gr)) a).impI.enlarge
    · exact max_le le_rfl (fit (by rw [depth]; omega))
    · omega
  exact pad (v.andI w (fit (by simp only [depth_and,depth]; omega))) (by omega)

/-- Progress for the actual five-slot agreement test. The common cut is
fixed. The proof is uniform under all later extensions, including the
one that binds the index and the one that binds its arbitrary output. -/
theorem progress (v : Pf Γ (good i) 0)
    (l : Pf Γ (history g i P) d) (r : Pf Γ (history f i Q) d)
    (sp : depth P ≤ 500) (sq : depth Q ≤ 500) (loc : Local g f P Q) :
    Progressive Γ agrees (slots g f i) (d+32768) := by
  intro k Ξ ρ ext b _ old
  let h := HF.Formula.mem b (ρ i)
  let Θ := h :: Ξ
  rw [beforeAt,agreementAt] at old
  rw [agreementAt]
  have pre : Pf Ξ (prior (ρ g) (ρ f) (ρ i) b) 51 := old
  have bnd : Pf Θ h 0 := get List.mem_cons_self
  have outer : Pf Θ (good (ρ i)) 0 := extra h (carry ext v)
  have a : Previous Θ (ρ g) (ρ f) b := previous outer bnd (extra h pre)
  have e : Force.extend (Fin.succ ∘ ρ) Γ (lift Θ) :=
    fun _ k => by
      rw [← Line.rename_comp]
      exact List.mem_map_of_mem (List.mem_cons_of_mem _ (ext _ k))
  have z : Pf (lift Θ) (.mem b.succ ((Fin.succ ∘ ρ) i)) 0 := bnd.subst Fin.succ
  have t := combine (read l sp e b.succ 0 z) (read r sq e b.succ 0 z)
    (loc (Fin.succ ∘ ρ) b.succ 0 a.fresh) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (by rw [depth_rename]; exact sp) (by rw [depth_rename]; exact sq)
  have q : Pf Ξ (h.imp (atPoint (ρ g) (ρ f) b)) (d+32768) := by
    apply t.allI.impI.enlarge
    · simp only [h,price,depth,DecoderLookup.iffDepth,DecoderLookup.entryDepth,K]; decide
    · omega
  exact q

/-- The paid agreement rule with its progress and number premises
derived from the region. The only variation between the two tables
is the local syntax of their one-step operations. -/
theorem compareAt (env : Order.EqEnv Γ)
    (region : Pf Γ (rename (fun _ => U) Line.regionF) e)
    (inputs : Force.extend θ DecoderLookup.inputs Γ)
    (ni : Pf Γ (number i) 512) (bi : Pf Γ (.mem b i) 0)
    (l : Pf Γ (history g i P) d) (r : Pf Γ (history f i Q) d)
    (sp : depth P ≤ 500) (sq : depth Q ≤ 500) (loc : Local g f P Q) :
    Pf Γ (atPoint g f b) (max d e + 65536) := by
  let Θ := good i :: Γ
  have q : Pf Θ (good i) 0 := get List.mem_cons_self
  have z := extra (good i) bi
  have c : Progressive Θ agrees (slots g f i) (d+32768) := progress q (extra _ l) (extra _ r) sp sq loc
  have h := Strong.agreement c (env.push _) (extra _ region)
    (Force.comp inputs (Force.addContext Γ _)) (pad (lower q z) (by decide))
  have a : Pf Θ (atPoint g f b) (max (d+32768+16384) e + 201) := ap h z
  have x := goodCut env region inputs ni
  apply (x.cut a).enlarge
  · have small : depth (good i) ≤ 100 := of_decide_eq_true rfl
    simp only [price,depth,atPointDepth,K]
    omega
  · omega

end Q5Bounds.Frontend.SetProof.HistoryAgreement
end
