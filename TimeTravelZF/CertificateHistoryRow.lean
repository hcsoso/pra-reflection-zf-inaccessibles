import TimeTravelZF.CertificateFormInduction

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Maximal
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly HistoryInduction
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

variable {g p q : Term n}

def payload (u : Program 2) (w g b a : Term n) :=
  cons (seq w g (.binary u b a)) (cons b a)

def install (u : Program 2) (ctx : Proof Δ (envOk w g)) (budget : Proof Δ (expression w b))
    (property : Proof Δ (well (.unary .succ w) a)) :
    Proof Δ (.eq (.unary (TI.check u) (payload u w g b a)) (seq w g (.binary u b a))) := by
  let z := payload u w g b a
  let xs : Fin 1 → Term n := Fin.cases z Fin.elim0
  have i : Proof Δ (.eq (.app (.proj 0) xs) z) := .equation (.proj 0 xs)
  have hd := MP.left i
  have hw := MP.left hd
  have hg := MP.left (MP.right hd)
  have hb := MP.left (MP.right i)
  have ha := MP.right (MP.right i)
  have r : Proof Δ (.eq (.app (TI.frame u) xs) (seq w g (.binary u b a))) :=
    pairAt hw (pairAt hg (binaryComp u _ _ xs hb ha))
  have eq : Proof Δ (.eq (.app (TI.rebuild u) xs) z) := pairAt r (pairAt hb ha)
  have ec := (binaryComp Context.valid _ _ xs hg hw).eqTrans ctx
  have eb := (binaryComp Expression.valid _ _ xs hb hw).eqTrans budget
  have ea := (binaryComp Sentence.valid _ _ xs ha (unaryComp .succ _ xs hw)).eqTrans property
  exact matched i eq (matched ec (constantAt 1 xs)
    (matched eb (constantAt 1 xs) (matched ea (constantAt 1 xs) r)))

def tiCode (L : Language) (w g b a : Term n) :=
  cons .one (payload (TI.build L) w g b a)

def ti (L : Language) (ctx : Proof Δ (envOk w g)) (budget : Proof Δ (expression w b))
    (property : Proof Δ (well (.unary .succ w) a)) :
    Proof Δ ((rules L).ok (tiCode L w g b a) w g (.binary (TI.build L) b a)) :=
  (rules L).axiomRow (install (TI.build L) ctx budget property)

end TimeTravelZF.Arithmetic.Certificate.Maximal