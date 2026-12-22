import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineBridge
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Rise
open Program PRLogic PRA Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open TreeScan TreeScan.Travel Script.Scan
open Parameter.ScanTable
open Parameter.ScanTable.Lift (rises)
open Dynamic.Session.Prune (branch)
open Transfer Aux Aux.Replay
set_option maxRecDepth 9000
set_option maxHeartbeats 400000
set_option pp.maxSteps 120
variable {n : Nat} {Δ : List (Formula n)} {S : Slot 2}
variable {p q r s t u : Program 3} {x y z : Term n}

def liftChoice (a b c d e f : Term n) :=
  Formula.imp (.eq (TreeScan.choose a b) e) (.imp (.eq (TreeScan.choose c d) f)
    (.imp (rises a c) (.imp (rises b d) (rises e f))))

def liftProof (a b c d e f : Term n) : Proof [] (liftChoice a b c d e f) := by
  let Γ := [Formula.eq e .one,rises b d,rises a c,Formula.eq (TreeScan.choose c d) f,
    Formula.eq (TreeScan.choose a b) e]
  have old : Proof Γ (.eq (TreeScan.choose a b) e) := .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
  have new : Proof Γ (.eq (TreeScan.choose c d) f) := .logical (.premise (.succ (.succ (.succ .zero))))
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (new.symmEq.eqTrans ?_)))))
  refine chooseCases (old.eqTrans assumeEq) (.impIntro (firstChoice _ ?_)) (.impIntro (secondChoice _ ?_))
  · exact .impElim (.logical (.premise (.succ (.succ (.succ .zero))))) assumeEq
  · exact .impElim (.logical (.premise (.succ (.succ .zero)))) assumeEq

def law := liftChoice (.var (n := 6) 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

def liftBoth (gt : 3 < S.arity) (p q r s t u : Program 3) (x : Term n)
    (a : Procedure S Δ (rises (branchValue p t x) (branchValue r u x)))
    (b : Procedure S Δ (rises (branchValue q t x) (branchValue s u x))) :
    Procedure S Δ (rises (branchValue (eitherP p q) t x) (branchValue (eitherP r s) u x)) := by
  let σ : Fin 6 → Term n := Fin.cases (branchValue p t x) (Fin.cases (branchValue q t x)
    (Fin.cases (branchValue r u x) (Fin.cases (branchValue s u x)
      (Scan.slots (branchValue (eitherP p q) t x) (branchValue (eitherP r s) u x)))))
  have bound : Slot.formulaPeak law < 4 := by decide
  have y : Procedure S Δ (law.subst σ) :=
    .fixed σ (liftProof _ _ _ _ _ _) (Nat.lt_of_lt_of_le bound gt)
  simp only [law,liftChoice,rises,TreeScan.choose,requireOne,Formula.subst,Term.subst_ternary,
    Term.subst_binary,Term.subst_one,Term.subst_zero,Term.subst] at y
  exact (((y.impElim (.small gt (branch p q t x).symmEq)).impElim (.small gt (branch r s u x).symmEq)).impElim a).impElim b

def grows (p q : Program 3) (x : Term n) := rises (.unary (TreeScan.scan p) x) (.unary (TreeScan.scan q) x)
structure Local (p q : Program 3) where
  width : Nat
  row : ∀ {n : Nat} {Δ : List (Formula n)} {S : Slot 2}, 3 < S.arity → width ≤ S.arity →
    ∀ (t u : Program 3) (x : Term n), Procedure S Δ (grows t u (TreeScan.lhs x)) →
    Procedure S Δ (grows t u (TreeScan.rhs x)) →
    Procedure S Δ (rises (branchValue p t x) (branchValue q u x))

def Local.both (a : Local p r) (b : Local q s) : Local (eitherP p q) (eitherP r s) :=
  ⟨max a.width b.width,fun gt h t u x l m => liftBoth gt p q r s t u x
    (a.row gt (Nat.max_le.mp h).1 t u x l m) (b.row gt (Nat.max_le.mp h).2 t u x l m)⟩

def fixed (pf : Proof [] (Lift.schema p)) : Local p p where
  width := Slot.formulaPeak (Lift.schema p) + 1
  row := by
    intro n Δ S gt bound t u x l r
    let a := TreeScan.lhs x
    let b := TreeScan.rhs x
    let σ : Fin 5 → Term n := Fin.cases x (Fin.cases (.unary (TreeScan.scan t) a)
      (TreeScan.input (.unary (TreeScan.scan t) b) (.unary (TreeScan.scan u) a) (.unary (TreeScan.scan u) b)))
    have row : Procedure S Δ ((Lift.schema p).subst σ) := .fixed σ pf bound
    simp only [Lift.schema,Lift.monotone,rises,Formula.subst,Term.subst_ternary,Term.subst_one,Term.subst] at row
    exact (row.impElim l).impElim r

def empty (p : Program 3) : Local (.zero 3) p where
  width := 0
  row := by
    intro n Δ S gt _ t u x l r
    refine .small gt (.impIntro (.absurd (.impElim ⟨.succNotZero .zero,fun _ _ => trivial⟩ ?_)))
    exact .eqTrans (ArithmeticRow.symmEq (.logical (.premise .zero)))
      ⟨.equation (.zero (TreeScan.input x (.unary (TreeScan.scan t) (TreeScan.lhs x))
        (.unary (TreeScan.scan t) (TreeScan.rhs x)))),fun _ _ => trivial⟩

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Rise
