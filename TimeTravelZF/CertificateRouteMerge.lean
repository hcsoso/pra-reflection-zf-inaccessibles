import TimeTravelZF.CertificateRouteTransform

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

def scheme (a b : Term n) :=
  arrow (Assembly.neg a) (arrow (Assembly.neg b) (Assembly.neg (arrow (Assembly.neg a) b)))

def combineCode (w g a b : Term n) :=
  let A := Assembly.neg a
  let B := Assembly.neg b
  let C := arrow A b
  let g₁ := cons A g
  let g₂ := cons B g₁
  let g₃ := cons C g₂
  let head := atDepth w g A [C,B]
  let tail := atDepth w g₁ B [C]
  let value := Assembly.row w g₃ b 2 (cons (firstCode w g₂ C) head)
  let bad := Assembly.row w g₃ bottom 2 (cons tail value)
  let proof := Assembly.row w g (scheme a b) 1
    (Assembly.row w g₁ (arrow B (Assembly.neg C)) 1 (Assembly.row w g₂ (Assembly.neg C) 1 bad))
  embedCode proof w g (scheme a b)

def combineOk (L : HistoryInduction.Language) (ctx : Proof Δ (envOk w g))
    (left : Proof Δ (well w a)) (right : Proof Δ (well w b)) :
    Proof Δ ((rules L).ok (combineCode w g a b) w g (scheme a b)) := by
  let A := Assembly.neg a
  let B := Assembly.neg b
  let C := arrow A b
  have ha := negOk left
  have hb := negOk right
  have hc := arrowOk ha right
  have one := extendEnv ha ctx
  have two := extendEnv hb one
  have three := extendEnv hc two
  have arg := underPrefix (g := g) [C,B] three ha
  have no := underPrefix (g := cons A g) [C] three hb
  have value := applyRow three right (Assembly.premise two hc) arg
  have bad := applyRow three (bottomOk _) no value
  exact embed L (introArithmetic ctx ha (arrowOk hb (negOk hc))
    (introArithmetic one hb (negOk hc) (introArithmetic two hc (bottomOk _) bad)))

def merge (w g a b h r : Term n) :=
  MP.code (Assembly.neg b) (MP.code (Assembly.neg a) (combineCode w g a b) h) r

def mergeOk {h r : Term n} (ctx : Proof Δ (envOk w g))
    (left : Proof Δ (well w a)) (right : Proof Δ (well w b))
    (head : Proof Δ ((rules L).ok h w g (Assembly.neg a)))
    (tail : Proof Δ ((rules L).ok r w g (Assembly.neg b))) :
    Proof Δ ((rules L).ok (merge w g a b h r) w g (Assembly.neg (arrow (Assembly.neg a) b))) :=
  MP.execute (rules L).last (MP.execute (rules L).last (combineOk L ctx left right) head) tail

def stopCode (w g : Term n) :=
  embedCode (Assembly.row w g (Assembly.neg bottom) 1 (firstCode w g bottom)) w g (Assembly.neg bottom)

def stopOk (L : HistoryInduction.Language) (ctx : Proof Δ (envOk w g)) :
    Proof Δ ((rules L).ok (stopCode w g) w g (Assembly.neg bottom)) :=
  embed L (introArithmetic ctx (bottomOk _) (bottomOk _) (Assembly.premise ctx (bottomOk _)))

end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode