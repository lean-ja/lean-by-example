import LeanByExample.EXTRA.Janken --#

def main : IO Unit := do
  IO.println "私とじゃんけんをしよう！"
  IO.println "グー、チョキ、パーのどれかを選んで！"
  let some yourHand ← getUserHand | return ()
  IO.println s!"{yourHand}を選んだんだね！"
