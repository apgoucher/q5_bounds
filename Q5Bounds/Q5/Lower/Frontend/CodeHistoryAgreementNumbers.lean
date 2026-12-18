import Q5Bounds.Q5.Lower.Frontend.CodeStrongAgreement

/-! # The numerical cut is transitive and contains only numbers

Induction uses exactly the previously selected five-slot number test.
-/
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

def transF (i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (.all (.imp (.mem 0 1) (.mem 0 i.succ.succ))))

def lowerF (i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (number 0))

def good (i : Fin n) :=
  andF (number i) (andF (.imp (.mem i i) .bot) (andF (transF i) (lowerF i)))

theorem atNum (σ : Fin 4 → Fin n) (i : Fin n) :
    test DecoderLookup.numTest σ i = good i := rfl

private theorem split (x : Pf Γ (orF p q) d)
    (u : Pf (p :: Γ) t e) (v : Pf (q :: Γ) t e)
    (hp : depth p ≤ 100) (hq : depth q ≤ 100) (ht : depth t ≤ 100) :
    Pf Γ t (max d e + 24) := by
  let a := t.imp .bot
  have neg : Pf (a :: Γ) a 0 := get List.mem_cons_self
  have b := (extra p neg).mp ((u.impI.weaken (Θ:=p :: a :: Γ)
    (fun _ k => .tail _ (.tail _ k))).mp (Deriv.hyp List.mem_cons_self))
  have y := (extra _ x).mp b.impI
  have z := (v.impI.weaken (Θ:=a :: Γ) (fun _ k => .tail _ k)).mp y
  apply (neg.mp z).impI.classical.enlarge
  · simp only [a,price,depth,K]
    omega
  · omega

private theorem casesOf (s : Pf Γ (successor i j) 24) (x : Fin n) :
    Pf Γ ((HF.Formula.mem x j).imp (orF (.mem x i) (.eq x i))) 50 ∧
    Pf Γ ((orF (.mem x i) (.eq x i)).imp (.mem x j)) 50 := by
  have t : Pf Γ (Superhuge.both (.mem x j) (orF (.mem x i) (.eq x i))) 26 :=
    (s.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact ⟨t.left (of_decide_eq_true rfl),t.right (of_decide_eq_true rfl)⟩

private theorem old (s : Pf Γ (successor i j) 24) (x : Pf Γ (.mem b i) d) :
    Pf Γ (.mem b j) (d+64) := by
  let a := HF.Formula.imp (.mem b i) .bot
  have bad := ap (get (Γ:=a :: Γ) (d:=0) List.mem_cons_self) (extra _ x)
  have h : Pf Γ (orF (.mem b i) (.eq b i)) (d+13) :=
    (extra ((HF.Formula.eq b i).imp .bot) bad).impI.classical.impI.enlarge
      (of_decide_eq_true rfl) (by omega)
  exact pad (ap (casesOf s b).2 h) (by omega)

private theorem member (env : Order.EqEnv Γ) (s : Pf Γ (successor i j) 24) :
    Pf Γ (.mem i j) 51 := by
  have x : Pf Γ (orF (.mem i i) (.eq i i)) 4 :=
    (extra ((HF.Formula.mem i i).imp .bot)
      (Order.AtRank.refl (k:=K) (by decide) env i)).impI.enlarge (of_decide_eq_true rfl) le_rfl
  exact ap (casesOf s i).2 x

theorem descend (v : Pf Γ (good i) d) (h : Pf Γ (.mem b i) e) (k : Pf Γ (.mem c b) 512) :
    Pf Γ (.mem c i) (max (max d e) 512 + 128) := by
  have t : Pf Γ (transF i) (d+72) := ((v.right (of_decide_eq_true rfl)).right
    (of_decide_eq_true rfl)).left (of_decide_eq_true rfl)
  have u : Pf Γ ((HF.Formula.mem b i).imp (.all (.imp (.mem 0 b.succ)
      (.mem 0 i.succ)))) (d+74) := (t.allE b).enlarge (of_decide_eq_true rfl) le_rfl
  have y : Pf Γ ((HF.Formula.mem c b).imp (.mem c i)) (max (d+74) e+3) :=
    ((ap u h).allE c).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap y k) (by omega)

theorem lower (v : Pf Γ (good i) d) (h : Pf Γ (.mem b i) e) :
    Pf Γ (number b) (max d e + 80) := by
  have t : Pf Γ (lowerF i) (d+72) := ((v.right (of_decide_eq_true rfl)).right
    (of_decide_eq_true rfl)).right (of_decide_eq_true rfl)
  have u : Pf Γ ((HF.Formula.mem b i).imp (number b)) (d+74) :=
    (t.allE b).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap u h) (by omega)

private theorem irr (env : Order.EqEnv Γ) (s : Pf Γ (successor i j) 24)
    (v : Pf Γ (good i) 51) : Pf Γ (.imp (.mem j j) .bot) 1024 := by
  let p := HF.Formula.mem j j
  have a := ap (extra p (casesOf s j).1) (get (d:=0) List.mem_cons_self)
  have t := member env s
  have l := descend (extra (.mem j i) (extra p v)) (b:=j)
    (get (d:=0) List.mem_cons_self) (extra _ (extra _ (pad t (by decide))))
  let u := HF.Formula.eq j i
  have r := ap (Order.AtRank.mem (k:=K) (by decide) ((env.push p).push u)
    (Order.AtRank.refl (by decide) ((env.push p).push u) i)
    (get (d:=0) List.mem_cons_self)) (extra _ (extra _ t))
  have z := split a l (pad r (by decide)) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have h := (v.right (of_decide_eq_true rfl)).left (of_decide_eq_true rfl)
  exact (ap (extra p h) z).impI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem transStep (env : Order.EqEnv Γ) (s : Pf Γ (successor i j) 24)
    (v : Pf Γ (good i) 51) : Pf Γ (transF j) 1024 := by
  let a := HF.Formula.mem 0 j.succ
  let b := HF.Formula.mem (0 : Fin (n+2)) 1
  let Θ := b :: (a :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
  let t := HF.Formula.mem (1 : Fin (n+2)) i.succ.succ
  let p := HF.Formula.eq (1 : Fin (n+2)) i.succ.succ
  have w : Pf Θ (successor i.succ.succ j.succ.succ) 24 := Strong.raise b (Strong.raise a s)
  have e := (env.next a).next b
  have z : Pf Θ b 512 := get List.mem_cons_self
  have q := ap (casesOf w 1).1 (get (d:=0) (.tail _ List.mem_cons_self))
  have m : Pf Θ (good i.succ.succ) 51 := Strong.raise b (Strong.raise a v)
  have l := descend (extra t m) (b:=1) (get (d:=0) List.mem_cons_self) (extra _ z)
  have r := ap (Order.AtRank.mem (k:=K) (by decide) (e.push p)
    (Order.AtRank.refl (by decide) (e.push p) 0) (get (d:=0) List.mem_cons_self))
    (extra p z)
  have d := split q l (pad r (by decide)) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact (old w d).impI.allI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem lowerStep (env : Order.EqEnv Γ) (s : Pf Γ (successor i j) 24)
    (v : Pf Γ (good i) 51) (ni : Pf Γ (number i) 512) : Pf Γ (lowerF j) 1024 := by
  let a := HF.Formula.mem 0 j.succ
  let Θ := a :: Γ.map (rename Fin.succ)
  let t := HF.Formula.mem (0 : Fin (n+1)) i.succ
  let p := HF.Formula.eq (0 : Fin (n+1)) i.succ
  have w : Pf Θ (successor i.succ j.succ) 24 := Strong.raise a s
  have q := ap (casesOf w 0).1 (get (d:=0) List.mem_cons_self)
  have m : Pf Θ (good i.succ) 51 := Strong.raise a v
  have l := lower (extra t m) (b:=0) (get (d:=0) List.mem_cons_self)
  have e := (env.next a).push p
  have f : Pf (p :: Θ) (number i.succ) 512 := extra _ (Strong.raise a ni)
  have u : Pf (p :: Θ) p 0 := get List.mem_cons_self
  have eq := Order.AtRank.symm (k:=K) (by decide) e u
  have z := Order.AtRank.congr e (number (0 : Fin 1)) (k:=K) (d:=5) (of_decide_eq_true rfl)
    (fun _ => i.succ) (fun _ => 0) (fun _ => ⟨eq,pad u (by decide)⟩) (by decide)
  have r : Pf (p :: Θ) (number 0) 513 := ap z f
  have d := split q (pad l (by decide)) r (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact d.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem assemble (v : Pf Γ (number i) 512) (r : Pf Γ (.imp (.mem i i) .bot) 1024)
    (tr : Pf Γ (transF i) 1024) (l : Pf Γ (lowerF i) 1024) : Pf Γ (good i) 8192 := by
  have x := tr.andI l (of_decide_eq_true rfl)
  have y := r.andI x (of_decide_eq_true rfl)
  exact pad (v.andI y (of_decide_eq_true rfl)) (by decide)

private theorem vacuous {u : HF.Formula (n+1)} (h : depth u ≤ 100)
    (z : Pf Γ (empty i) 24) : Pf Γ (.all (.imp (.mem 0 i.succ) u)) 1024 := by
  let a := HF.Formula.mem 0 i.succ
  have neg : Pf (Γ.map (rename Fin.succ)) (a.imp .bot) 26 :=
    z.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have bad := ap (extra a neg) (get (d:=0) List.mem_cons_self)
  apply (extra (u.imp .bot) bad).impI.classical.impI.allI.enlarge
  · simp only [a,price,depth,K]; omega
  · omega

theorem numCases (env : Order.EqEnv Γ) (σ : Fin 4 → Fin n) :
    Cases Γ DecoderLookup.numTest σ 8192 := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro k Ξ f ext x z nx
    rw [atNum]
    apply assemble nx
    · exact (z.allE x).enlarge (of_decide_eq_true rfl) (by decide)
    · exact vacuous (of_decide_eq_true rfl) z
    · exact vacuous (of_decide_eq_true rfl) z
  intro k Ξ f ext x y s nx ny v
  rw [atNum] at v ⊢
  have a := env.map ext
  exact assemble ny (irr a s v) (transStep a s v) (lowerStep a s v nx)

theorem goodCut (env : Order.EqEnv Γ)
    (r : Pf Γ (rename (fun _ => U) Line.regionF) e)
    (inputs : Force.extend θ DecoderLookup.inputs Γ)
    (ni : Pf Γ (number i) 512) :
    Pf Γ (good i) (max (8192+648) e + 200) := by
  apply withDomain r (of_decide_eq_true rfl)
  intro k Ξ f ext X w
  have a := numCases (env.map ext) (fun _ => f i)
  have t : Pf Ξ (number (f i)) 512 := carry ext ni
  exact a.induct w (paid (Force.comp inputs ext)
    (P:=DecoderLookup.numTest) List.mem_cons_self) t

end Q5Bounds.Frontend.SetProof.HistoryAgreement
end
