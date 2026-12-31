FROM python:3.11-slim

# Install ffmpeg for audio extraction and 1080p/2K/4K stream merging
RUN apt-get update && \
    apt-get install -y --no-install-recommends ffmpeg ca-certificates && \
    rm -rf /var/lib/apt/lists/*

WORKDIR /app

COPY requirements.txt .
RUN pip install --no-cache-dir -r requirements.txt

COPY bot.py .

ENV PYTHONUNBUFFERED=1
CMD ["python", "bot.py"]
