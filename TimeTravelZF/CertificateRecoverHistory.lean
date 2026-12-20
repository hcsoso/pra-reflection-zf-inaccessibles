import TimeTravelZF.CertificateRecoverStop

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template
open Program PRLogic PRA Scan Assembly HistoryInduction
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Maximal (existsCode)
variable {n : Nat} {Δ : List (Formula n)} {w g a b c : Term n}
variable {L : Language}

structure HistoryRow (L : Language) (Δ : List (Formula n)) (w g a : Term n) where
  code : Term n
  check : Proof Δ ((rules L).ok code w g a)

def Row.history (h : Row Δ w g a) (L : Language) : HistoryRow L Δ w g a :=
  ⟨_,embed L h.check⟩

namespace HistoryRow

def cast (r : HistoryRow L Δ w g a) (e : Proof Δ (.eq a b)) : HistoryRow L Δ w g b :=
  ⟨_,r.check.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) e))⟩

def context (r : HistoryRow L Δ w g a) (e : Proof Δ (.eq g b)) : HistoryRow L Δ w b a :=
  ⟨_,r.check.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode e (.refl _)))⟩

def apply (r : HistoryRow L Δ w g (arrow a b)) (h : HistoryRow L Δ w g a) :
    HistoryRow L Δ w g b :=
  ⟨_,MP.execute (rules L).last r.check h.check⟩

def discharge (r : HistoryRow L Δ w (cons a g) b) : HistoryRow L Δ w g (arrow a b) :=
  ⟨_,introduce (MP.dispatch (rules L).last) r.check⟩

def byContradiction (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (well w a))
    (bad : HistoryRow L Δ w (cons (Assembly.neg a) g) bottom) : HistoryRow L Δ w g a :=
  ⟨_,restore L ctx ok bad.check⟩

def scopeHit (ctx : Proof Δ (envOk w (cons a g))) :
    Proof Δ (.eq (.ternary Shift.scope w (cons a g) (outerCtx (cons a g))) .one) := by
  let xs := Scan.inputs w (cons a g) (outerCtx (cons a g))
  have i : Proof Δ (.eq (.app (.proj 0) xs) w) := .equation (.proj 0 xs)
  have j : Proof Δ (.eq (.app (.proj 1) xs) (cons a g)) := .equation (.proj 1 xs)
  have k : Proof Δ (.eq (.app (.proj 2) xs) (outerCtx (cons a g))) := .equation (.proj 2 xs)
  exact takeSucc (.proj 1) (.zero 3) _ xs (j.eqTrans (nodeEq _ _))
    (MP.matched ((binaryComp Context.valid _ _ xs j i).eqTrans ctx) (constantAt 1 xs)
      (MP.matched k (unaryComp Shift.liftContext _ xs j) (constantAt 1 xs)))

def general (ctx : Proof Δ (envOk w (cons a g)))
    (h : HistoryRow L Δ (.unary .succ w) (outerCtx (cons a g)) b) :
    HistoryRow L Δ w (cons a g) (bind b) :=
  ⟨_,(rules L).generalize (scopeHit ctx) h.check⟩

end HistoryRow
end TimeTravelZF.Arithmetic.Certificate.Template
