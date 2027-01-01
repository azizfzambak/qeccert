cd /home/user/x
ls d5*.jobs | xargs -P 4 -I{} sh -c 'e=$(basename {} .jobs); ./exact $e.model {} > $e.exact'
echo done > exact.done
