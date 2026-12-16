import TimeTravelZF.RenameReads

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Rename
open Script.Scan

def atNeg (s : Program 2) (a r k : Term n) (fit : Proof Δ (Internal.lower r (negCode a))) :
    Proof Δ (.eq (entry s (negCode a) r k) (negCode (entry s a r k))) := by
  let xs := args s (negCode a) r k
  have t := top (Δ := Δ) s 2 a r k
  have out := read (payload s 2 a r k) (allowance s _ r k) (sameLevel fit (bodySmaller _ _))
  refine (courseEquation (Renaming.step s) (key (negCode a) r) k).eqTrans ?_
  unfold Renaming.step
  exact binaryComp .nodeCode _ _ xs t (skipLt 2 0 _ t (takeLt 2 _ t out))

def atJoin (s : Program 2) (a b r k : Term n) (fit : Proof Δ (Internal.lower r (sourceJoin a b))) :
    Proof Δ (.eq (entry s (sourceJoin a b) r k)
      (sourceJoin (entry s a r k) (entry s b r k))) := by
  let xs := args s (sourceJoin a b) r k
  have t := top (Δ := Δ) s 3 (.binary .pairCode a b) r k
  have p := payload (Δ := Δ) s 3 (.binary .pairCode a b) r k
  have l := (unaryComp .leftCode _ xs p).eqTrans (pairFields.left a b)
  have u := (unaryComp .rightCode _ xs p).eqTrans (pairFields.right a b)
  have ra := read l (allowance s _ r k) (sameLevel fit (leftSmaller _ _ _))
  have rb := read u (allowance s _ r k) (sameLevel fit (rightSmaller _ _ _))
  refine (courseEquation (Renaming.step s) (key (sourceJoin a b) r) k).eqTrans ?_
  unfold Renaming.step
  exact binaryComp .nodeCode _ _ xs t (skipLt 2 1 _ t (skipLt 3 0 _ t
    (takeLt 3 _ t (binaryComp .pairCode _ _ xs ra rb))))

def atExists (s : Program 2) (a r k : Term n) (fit : Proof Δ (Internal.lower r (existsCode a))) :
    Proof Δ (.eq (entry s (existsCode a) r k)
      (existsCode (entry s a (.unary .pred r) k))) := by
  let xs := args s (existsCode a) r k
  have t := top (Δ := Δ) s 4 a r k
  have v := unaryComp (Δ := Δ) .pred remaining xs (allowance s _ r k)
  have out := read (payload s 4 a r k) v (underBinder fit (bodySmaller _ _))
  refine (courseEquation (Renaming.step s) (key (existsCode a) r) k).eqTrans ?_
  unfold Renaming.step
  exact binaryComp .nodeCode _ _ xs t (skipLt 2 2 _ t (skipLt 3 1 _ t (skipLt 4 0 _ t out)))

def launch (s : Program 2) (a b : Term n) :
    Proof Δ (.eq (.binary (formulaRename s) a b) (entry s a a (key a b))) := by
  let xs : Fin 2 → Term n := Fin.cases a (Fin.cases b Fin.elim0)
  have i : Proof Δ (.eq (.app (.proj 0) xs) a) := .equation (.proj 0 xs)
  exact binaryComp (paramCourse (Renaming.step s)) _ .pairCode xs
    (binaryComp .pairCode _ _ xs i i) (.refl _)

def liftLaunch (a : Term n) :
    Proof Δ (.eq (.unary formulaLift a) (entry liftIndex a a (key a .zero))) := by
  let xs : Fin 1 → Term n := Fin.cases a Fin.elim0
  exact (binaryComp (formulaRename liftIndex) (.proj 0) (.zero 1) xs
    (.equation (.proj 0 xs)) (.equation (.zero xs))).eqTrans (launch _ _ _)

end TreeScan.Rename
end TimeTravelZF.Aux.Replay.Numeric.Internal
